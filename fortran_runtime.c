#include "fortran_runtime.h"

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <ctype.h>
#include <time.h>
#include <limits.h>
#include <math.h>
#ifdef _WIN32
#include <direct.h>
#include <windows.h>
#else
#include <unistd.h>
#endif

static int saved_argc = 0;
static char **saved_argv = NULL;

int read_first_int_s(const char *s, int *out);
int read_first_float_s(const char *s, float *out);
int read_first_double_s(const char *s, double *out);
int read_first_word_s(const char *s, char *out, int len);
int read_first_word_alloc_s(const char *s, char **out);
void get_environment_variable_full_s(const char *name, char *dst, int len, int *len_out, int *status_out);

static char *tmp_str_buf(size_t need) {
   /* Reuse a small ring of heap buffers for transient string results. */
   enum { TMP_STR_RING = 64 };
   static char *buf[TMP_STR_RING] = {0};
   static size_t cap[TMP_STR_RING] = {0};
   static int slot = 0;
   int use = slot;
   char *out;
   slot = (slot + 1) % TMP_STR_RING;
   if (need + 1u > cap[use]) {
      char *tmp = (char *) realloc(buf[use], need + 1u);
      if (!tmp) {
         fprintf(stderr, "tmp_str_buf: out of memory\n");
         exit(1);
      }
      buf[use] = tmp;
      cap[use] = need + 1u;
   }
   out = buf[use];
   out[0] = '\0';
   return out;
}


int bit_size_int_s(int x) {
   (void) x;
   return (int) (sizeof(unsigned int) * CHAR_BIT);
}


long long bit_size_ll_s(long long x) {
   (void) x;
   return (long long) (sizeof(unsigned long long) * CHAR_BIT);
}


int btest_int_s(int x, int pos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   if (pos < 0 || (unsigned int) pos >= bits) return 0;
   return ((((unsigned int) x) >> pos) & 1u) ? 1 : 0;
}


int btest_ll_s(long long x, int pos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   if (pos < 0 || (unsigned int) pos >= bits) return 0;
   return ((((unsigned long long) x) >> pos) & 1ull) ? 1 : 0;
}


int ibits_int_s(int x, int pos, int len) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   unsigned int u = (unsigned int) x;
   unsigned int width;
   unsigned int mask;
   if (len <= 0 || pos < 0 || (unsigned int) pos >= bits) return 0;
   width = (unsigned int) len;
   if ((unsigned int) pos + width > bits) width = bits - (unsigned int) pos;
   if (width == 0) return 0;
   if (width >= bits) return (int) u;
   mask = (1u << width) - 1u;
   return (int) ((u >> pos) & mask);
}


long long ibits_ll_s(long long x, int pos, int len) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   unsigned long long u = (unsigned long long) x;
   unsigned int width;
   unsigned long long mask;
   if (len <= 0 || pos < 0 || (unsigned int) pos >= bits) return 0;
   width = (unsigned int) len;
   if ((unsigned int) pos + width > bits) width = bits - (unsigned int) pos;
   if (width == 0) return 0;
   if (width >= bits) return (long long) u;
   mask = (1ull << width) - 1ull;
   return (long long) ((u >> pos) & mask);
}


int ibset_int_s(int x, int pos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   if (pos < 0 || (unsigned int) pos >= bits) return x;
   return (int) (((unsigned int) x) | (1u << pos));
}


long long ibset_ll_s(long long x, int pos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   if (pos < 0 || (unsigned int) pos >= bits) return x;
   return (long long) (((unsigned long long) x) | (1ull << pos));
}


int ibclr_int_s(int x, int pos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   if (pos < 0 || (unsigned int) pos >= bits) return x;
   return (int) (((unsigned int) x) & ~(1u << pos));
}


long long ibclr_ll_s(long long x, int pos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   if (pos < 0 || (unsigned int) pos >= bits) return x;
   return (long long) (((unsigned long long) x) & ~(1ull << pos));
}


int ishft_int_s(int x, int shift) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   unsigned int u = (unsigned int) x;
   if (shift >= (int) bits || shift <= -(int) bits) return 0;
   if (shift >= 0) return (int) (u << shift);
   return (int) (u >> (-shift));
}


long long ishft_ll_s(long long x, int shift) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   unsigned long long u = (unsigned long long) x;
   if (shift >= (int) bits || shift <= -(int) bits) return 0;
   if (shift >= 0) return (long long) (u << shift);
   return (long long) (u >> (-shift));
}


int ishftc_int_s(int x, int shift, int size) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   unsigned int u = (unsigned int) x;
   unsigned int width = (size <= 0) ? bits : (unsigned int) size;
   unsigned int mask;
   unsigned int field;
   unsigned int rot;
   int sh;
   if (width == 0) return x;
   if (width > bits) width = bits;
   if (width == bits) {
      mask = ~0u;
   } else {
      mask = (1u << width) - 1u;
   }
   field = u & mask;
   sh = shift % (int) width;
   if (sh < 0) sh += (int) width;
   if (sh == 0) return x;
   if (width == bits) {
      rot = (field << sh) | (field >> (bits - (unsigned int) sh));
      return (int) rot;
   }
   rot = ((field << sh) | (field >> (width - (unsigned int) sh))) & mask;
   return (int) ((u & ~mask) | rot);
}


long long ishftc_ll_s(long long x, int shift, int size) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   unsigned long long u = (unsigned long long) x;
   unsigned int width = (size <= 0) ? bits : (unsigned int) size;
   unsigned long long mask;
   unsigned long long field;
   unsigned long long rot;
   int sh;
   if (width == 0) return x;
   if (width > bits) width = bits;
   if (width == bits) {
      mask = ~0ull;
   } else {
      mask = (1ull << width) - 1ull;
   }
   field = u & mask;
   sh = shift % (int) width;
   if (sh < 0) sh += (int) width;
   if (sh == 0) return x;
   if (width == bits) {
      rot = (field << sh) | (field >> (bits - (unsigned int) sh));
      return (long long) rot;
   }
   rot = ((field << sh) | (field >> (width - (unsigned int) sh))) & mask;
   return (long long) ((u & ~mask) | rot);
}


void mvbits_int_s(int from, int frompos, int len, int *to, int topos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   unsigned int width;
   unsigned int src;
   unsigned int mask;
   unsigned int field;
   unsigned int dest;
   if (!to || len <= 0 || frompos < 0 || topos < 0) return;
   if ((unsigned int) frompos >= bits || (unsigned int) topos >= bits) return;
   width = (unsigned int) len;
   if ((unsigned int) frompos + width > bits) width = bits - (unsigned int) frompos;
   if ((unsigned int) topos + width > bits) width = bits - (unsigned int) topos;
   if (width == 0) return;
   src = (unsigned int) from;
   if (width == bits) {
      mask = ~0u;
      field = src;
   } else {
      mask = (1u << width) - 1u;
      field = (src >> frompos) & mask;
   }
   dest = (unsigned int) (*to);
   if (width == bits) {
      *to = (int) field;
      return;
   }
   dest &= ~(mask << topos);
   dest |= (field << topos);
   *to = (int) dest;
}


void mvbits_ll_s(long long from, int frompos, int len, long long *to, int topos) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   unsigned int width;
   unsigned long long src;
   unsigned long long mask;
   unsigned long long field;
   unsigned long long dest;
   if (!to || len <= 0 || frompos < 0 || topos < 0) return;
   if ((unsigned int) frompos >= bits || (unsigned int) topos >= bits) return;
   width = (unsigned int) len;
   if ((unsigned int) frompos + width > bits) width = bits - (unsigned int) frompos;
   if ((unsigned int) topos + width > bits) width = bits - (unsigned int) topos;
   if (width == 0) return;
   src = (unsigned long long) from;
   if (width == bits) {
      mask = ~0ull;
      field = src;
   } else {
      mask = (1ull << width) - 1ull;
      field = (src >> frompos) & mask;
   }
   dest = (unsigned long long) (*to);
   if (width == bits) {
      *to = (long long) field;
      return;
   }
   dest &= ~(mask << topos);
   dest |= (field << topos);
   *to = (long long) dest;
}


int popcnt_int_s(int x) {
   unsigned int u = (unsigned int) x;
   int n = 0;
   while (u) {
      n += (int) (u & 1u);
      u >>= 1;
   }
   return n;
}


int popcnt_ll_s(long long x) {
   unsigned long long u = (unsigned long long) x;
   int n = 0;
   while (u) {
      n += (int) (u & 1ull);
      u >>= 1;
   }
   return n;
}


int poppar_int_s(int x) {
   return popcnt_int_s(x) & 1;
}


int poppar_ll_s(long long x) {
   return popcnt_ll_s(x) & 1;
}


int leadz_int_s(int x) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   unsigned int u = (unsigned int) x;
   unsigned int mask;
   int n = 0;
   if (u == 0u) return (int) bits;
   mask = 1u << (bits - 1u);
   while ((u & mask) == 0u) {
      ++n;
      u <<= 1;
   }
   return n;
}


int leadz_ll_s(long long x) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   unsigned long long u = (unsigned long long) x;
   unsigned long long mask;
   int n = 0;
   if (u == 0ull) return (int) bits;
   mask = 1ull << (bits - 1u);
   while ((u & mask) == 0ull) {
      ++n;
      u <<= 1;
   }
   return n;
}


int trailz_int_s(int x) {
   unsigned int bits = (unsigned int) (sizeof(unsigned int) * CHAR_BIT);
   unsigned int u = (unsigned int) x;
   int n = 0;
   if (u == 0u) return (int) bits;
   while ((u & 1u) == 0u) {
      ++n;
      u >>= 1;
   }
   return n;
}


int trailz_ll_s(long long x) {
   unsigned int bits = (unsigned int) (sizeof(unsigned long long) * CHAR_BIT);
   unsigned long long u = (unsigned long long) x;
   int n = 0;
   if (u == 0ull) return (int) bits;
   while ((u & 1ull) == 0ull) {
      ++n;
      u >>= 1;
   }
   return n;
}


int len_trim_s(const char *s) {
   /* Return the length after removing trailing blanks. */
   int n = (int) strlen(s);
   while (n > 0 && s[n - 1] == ' ') --n;
   return n;
}


const char *trim_s(const char *s) {
   /* Copy the string without trailing blanks. */
   if (!s) return tmp_str_buf(0);
   int n = len_trim_s(s);
   char *out = tmp_str_buf((size_t) n);
   memcpy(out, s, (size_t) n);
   out[n] = '\0';
   return out;
}


int str_eq_trim_s(const char *a, const char *b) {
   int na = len_trim_s(a ? a : "");
   int nb = len_trim_s(b ? b : "");
   if (na != nb) return 0;
   return strncmp(a ? a : "", b ? b : "", (size_t) na) == 0;
}


int str_cmp_trim_s(const char *a, const char *b) {
   int na = len_trim_s(a ? a : "");
   int nb = len_trim_s(b ? b : "");
   int n = na < nb ? na : nb;
   int cmp = strncmp(a ? a : "", b ? b : "", (size_t) n);
   if (cmp != 0) return cmp;
   return (na > nb) - (na < nb);
}


const char *adjustl_s(const char *s) {
   /* Shift leading blanks to the end, preserving total length. */
   if (!s) return tmp_str_buf(0);
   int n = (int) strlen(s);
   char *out = tmp_str_buf((size_t) n);
   int i = 0;
   while (i < n && s[i] == ' ') ++i;
   int m = n - i;
   if (m > 0) memcpy(out, s + i, (size_t) m);
   for (int k = m; k < n; ++k) out[k] = ' ';
   out[n] = '\0';
   return out;
}


const char *concat_s2(const char *a, const char *b) {
   /* Concatenate two CHARACTER values into a reusable temporary buffer. */
   int na = a ? (int) strlen(a) : 0;
   int nb = b ? (int) strlen(b) : 0;
   char *out = tmp_str_buf((size_t) (na + nb));
   if (na > 0) memcpy(out, a, (size_t) na);
   if (nb > 0) memcpy(out + na, b, (size_t) nb);
   out[na + nb] = '\0';
   return out;
}


const char *adjustr_s(const char *s) {
   /* Shift trailing blanks to the front, preserving total length. */
   if (!s) return tmp_str_buf(0);
   int n = (int) strlen(s);
   int m = len_trim_s(s);
   char *out = tmp_str_buf((size_t) n);
   if (m > n) m = n;
   for (int k = 0; k < n - m; ++k) out[k] = ' ';
   if (m > 0) memcpy(out + (n - m), s, (size_t) m);
   out[n] = '\0';
   return out;
}


const char *repeat_s(const char *s, int ncopy) {
   /* Concatenate the same source string ncopy times. */
   if (!s || ncopy <= 0) return tmp_str_buf(0);
   size_t used = 0;
   size_t m = strlen(s);
   size_t copies = (size_t) ncopy;
   size_t need = (m > 0u && copies > ((((size_t)-1) - 1u) / m)) ? (((size_t)-1) - 1u) : (m * copies);
   char *out = tmp_str_buf(need);
   for (int i = 0; i < ncopy; ++i) {
      if (m > 0u) memcpy(out + used, s, m);
      used += m;
   }
   out[used] = '\0';
   return out;
}


const char *substr_s(const char *s, int lo, int hi) {
   /* Extract a 1-based inclusive substring with Fortran bounds clipping. */
   if (!s) return tmp_str_buf(0);
   int n = (int) strlen(s);
   if (lo < 1) lo = 1;
   if (hi > n) hi = n;
   if (hi < lo) return tmp_str_buf(0);
   int m = hi - lo + 1;
   char *out = tmp_str_buf((size_t) m);
   memcpy(out, s + (lo - 1), (size_t) m);
   out[m] = '\0';
   return out;
}


char *copy_str_s(const char *s) {
   /* Make a stable heap copy of a string expression result. */
   const char *src = s ? s : "";
   size_t n = strlen(src);
   char *out = (char *) malloc(n + 1u);
   if (!out) return NULL;
   if (n > 0) memcpy(out, src, n);
   out[n] = '\0';
   return out;
}


int index_s(const char *s, const char *sub) {
   /* Return the 1-based position of the first matching substring. */
   const char *p = strstr(s, sub);
   return p ? (int) (p - s) + 1 : 0;
}


void assign_str(char *dst, int len, const char *src) {
   /* Assign into a fixed-length CHARACTER target with blank padding. */
   if (!dst || len < 0) return;
   const char *src_use = src;
   char *tmp = NULL;
   int n = 0;
   if (src_use) {
      n = (int) strlen(src_use);
      if (n > len) n = len;
      if (src_use >= dst && src_use <= dst + len) {
         tmp = (char *) malloc((size_t) n + 1u);
         if (tmp) {
            if (n > 0) memcpy(tmp, src_use, (size_t) n);
            tmp[n] = '\0';
            src_use = tmp;
         }
      }
   }
   for (int i = 0; i < len; ++i) dst[i] = ' ';
   if (src_use && n > 0) memcpy(dst, src_use, (size_t) n);
   dst[len] = '\0';
   if (tmp) free(tmp);
}


void assign_substr(char *dst, int len, int lo, int hi, const char *src) {
   /* Assign into a fixed-length substring slice using Fortran bounds rules. */
   if (!dst || len < 0) return;
   if (lo < 1) lo = 1;
   if (hi > len) hi = len;
   if (hi < lo) return;
   int span = hi - lo + 1;
   int n = src ? (int) strlen(src) : 0;
   if (n > span) n = span;
   if (n > 0) memmove(dst + (lo - 1), src, (size_t) n);
   for (int i = lo - 1 + n; i <= hi - 1; ++i) dst[i] = ' ';
   dst[len] = '\0';
}


void assign_str_alloc(char **dst, const char *src) {
   /* Replace a heap-backed CHARACTER element with a duplicated C string. */
   char *copy = NULL;
   const char *src_use = src ? src : "";
   size_t n = strlen(src_use);
   copy = (char *) malloc(n + 1u);
   if (!copy) return;
   if (n > 0) memcpy(copy, src_use, n);
   copy[n] = '\0';
   if (dst && *dst) free(*dst);
   if (dst) *dst = copy;
   else free(copy);
}


void free_str_array(char **arr, int n) {
   /* Free each heap-backed CHARACTER element and then its pointer array. */
   if (!arr) return;
   for (int i = 0; i < n; ++i) {
      if (arr[i]) free(arr[i]);
   }
   free(arr);
}


int scan_s(const char *s, const char *set) {
   /* Return the 1-based location of the first character found in set. */
   if (!s || !set) return 0;
   for (int i = 0; s[i] != '\0'; ++i) {
      if (strchr(set, s[i])) return i + 1;
   }
   return 0;
}


int scan_s_back(const char *s, const char *set) {
   /* Return the 1-based location of the last character found in set. */
   if (!s || !set) return 0;
   for (int i = (int) strlen(s) - 1; i >= 0; --i) {
      if (strchr(set, s[i])) return i + 1;
   }
   return 0;
}


static const char *skip_fmt_spaces_s(const char *p) {
   while (*p && (isspace((unsigned char) *p) || *p == '(' || *p == ',')) ++p;
   return p;
}


static int parse_int_field_s(const char **pp) {
   int v = 0;
   const char *p = *pp;
   while (isdigit((unsigned char) *p)) {
      v = v * 10 + (*p - '0');
      ++p;
   }
   *pp = p;
   return v;
}


static void parse_single_fmt_s(const char *fmt, int *leading_spaces, char *kind, int *width, int *prec) {
   const char *p = fmt ? fmt : "";
   *leading_spaces = 0;
   *kind = 'G';
   *width = 0;
   *prec = -1;
   p = skip_fmt_spaces_s(p);
   if (isdigit((unsigned char) *p)) {
      const char *save = p;
      int n = parse_int_field_s(&p);
      if (*p == 'x' || *p == 'X') {
         *leading_spaces = n;
         ++p;
         p = skip_fmt_spaces_s(p);
      } else {
         p = save;
      }
   }
   if ((p[0] == 'e' || p[0] == 'E') && (p[1] == 's' || p[1] == 'S')) {
      *kind = 'E';
      p += 2;
   } else if (*p) {
      *kind = (char) toupper((unsigned char) *p);
      ++p;
   }
   *width = parse_int_field_s(&p);
   if (*p == '.') {
      ++p;
      *prec = parse_int_field_s(&p);
   }
}


void print_fmt_str_s(const char *fmt, const char *value) {
   int spaces, width, prec;
   char kind;
   parse_single_fmt_s(fmt, &spaces, &kind, &width, &prec);
   for (int i = 0; i < spaces; ++i) putchar(' ');
   if (!value) value = "";
   if (width > 0) {
      printf("%*.*s", width, width, value);
   } else {
      printf("%s", value);
   }
}


void print_fmt_int_s(const char *fmt, int value) {
   int spaces, width, prec;
   char kind;
   (void) prec;
   parse_single_fmt_s(fmt, &spaces, &kind, &width, &prec);
   for (int i = 0; i < spaces; ++i) putchar(' ');
   if (width > 0) printf("%*d", width, value);
   else printf("%d", value);
}


void print_fmt_double_s(const char *fmt, double value) {
   int spaces, width, prec;
   char kind;
   parse_single_fmt_s(fmt, &spaces, &kind, &width, &prec);
   for (int i = 0; i < spaces; ++i) putchar(' ');
   if (prec < 0) prec = 6;
   if (kind == 'F') {
      if (width > 0) printf("%*.*f", width, prec, value);
      else printf("%.*f", prec, value);
   } else if (kind == 'E') {
      if (width > 0) printf("%*.*e", width, prec, value);
      else printf("%.*e", prec, value);
   } else {
      if (width > 0) printf("%*.*g", width, prec, value);
      else printf("%.*g", prec, value);
   }
}


static void parse_edit_descriptor_s(const char *fmt, char *kind, int *width, int *prec, int *exp_digits, int *min_digits) {
   /* One data edit descriptor such as (f0.6), (es22.5e4), (i5.3) or (g0). */
   const char *p = skip_fmt_spaces_s(fmt ? fmt : "");
   *kind = 'G';
   *width = 0;
   *prec = -1;
   *exp_digits = 0;
   *min_digits = 0;
   if ((p[0] == 'e' || p[0] == 'E') && (p[1] == 's' || p[1] == 'S')) {
      *kind = 'S';  /* ES */
      p += 2;
   } else if ((p[0] == 'e' || p[0] == 'E') && (p[1] == 'n' || p[1] == 'N')) {
      *kind = 'N';  /* EN */
      p += 2;
   } else if (*p) {
      *kind = (char) toupper((unsigned char) *p);
      ++p;
   }
   *width = parse_int_field_s(&p);
   if (*p == '.') {
      ++p;
      *prec = parse_int_field_s(&p);
      if (*kind == 'I') *min_digits = *prec;
   }
   if (*p == 'e' || *p == 'E') {
      ++p;
      *exp_digits = parse_int_field_s(&p);
   }
}


static void store_edited_field_s(char *dst, int dst_len, const char *field, int width) {
   /* Right-justify in WIDTH (asterisks when it does not fit; WIDTH 0 means
      minimal), place at the start of the internal record and blank-fill. */
   char stars[256];
   const char *src = field;
   int n = (int) strlen(field);
   int lead = 0;
   if (width > 0) {
      if (n > width) {
         int w = width < (int) sizeof(stars) - 1 ? width : (int) sizeof(stars) - 1;
         memset(stars, '*', (size_t) w);
         stars[w] = '\0';
         src = stars;
         n = w;
      } else {
         lead = width - n;
      }
   }
   for (int i = 0; i < dst_len; ++i) {
      int j = i - lead;
      dst[i] = (i < lead || j >= n) ? ' ' : src[j];
   }
   dst[dst_len] = '\0';
}


void write_fmt_real_str_s(char *dst, int dst_len, const char *fmt, double value) {
   /* Internal WRITE of one real under a run-time format (F, E, ES, EN, G). */
   char kind, field[512], mant[512];
   int width, prec, exp_digits, min_digits;
   if (!dst || dst_len < 0) return;
   parse_edit_descriptor_s(fmt, &kind, &width, &prec, &exp_digits, &min_digits);
   if (isnan(value)) {
      snprintf(field, sizeof(field), "NaN");
   } else if (isinf(value)) {
      snprintf(field, sizeof(field), "%sInfinity", value < 0.0 ? "-" : (width == 0 ? "" : "+"));
      if (width > 0 && width < 8) snprintf(field, sizeof(field), "%sInf", value < 0.0 ? "-" : "");
   } else if (kind == 'F') {
      if (prec < 0) prec = 0;
      snprintf(field, sizeof(field), "%.*f", prec, value);
      if (prec == 0) strcat(field, ".");  /* Fortran always writes the point */
   } else if (kind == 'E' || kind == 'S' || kind == 'D') {
      int e, nexp;
      char *epos;
      if (prec < 0) prec = 6;
      if (kind == 'S') {
         snprintf(mant, sizeof(mant), "%.*E", prec, value);
      } else {
         /* E: 0.ddd form, one more exponent than %E's d.dd form. */
         snprintf(mant, sizeof(mant), "%.*E", prec > 0 ? prec - 1 : 0, value);
      }
      epos = strchr(mant, 'E');
      e = epos ? atoi(epos + 1) : 0;
      if (epos) *epos = '\0';
      if (kind != 'S') {
         char digits[512];
         int k = 0;
         int neg = mant[0] == '-';
         for (const char *q = mant; *q; ++q) if (isdigit((unsigned char) *q)) digits[k++] = *q;
         digits[k] = '\0';
         if (value == 0.0) e = -1;
         snprintf(mant, sizeof(mant), "%s0.%s", neg ? "-" : "", digits);
         e += 1;
      }
      nexp = exp_digits > 0 ? exp_digits : 2;
      {
         int ae = e < 0 ? -e : e, need = 1;
         for (int t = ae; t >= 10; t /= 10) ++need;
         if (exp_digits == 0 && need > nexp) nexp = need;
         snprintf(field, sizeof(field), "%sE%c%0*d", mant, e < 0 ? '-' : '+', nexp, ae);
      }
   } else {
      /* G / G0: significant digits like list-directed output. */
      if (prec < 0) snprintf(field, sizeof(field), "%.17g", value);
      else snprintf(field, sizeof(field), "%.*G", prec > 0 ? prec : 1, value);
   }
   store_edited_field_s(dst, dst_len, field, width);
}


void write_fmt_int_str_s(char *dst, int dst_len, const char *fmt, long long value) {
   /* Internal WRITE of one integer under a run-time format (Iw, Iw.m, I0). */
   char kind, field[128];
   int width, prec, exp_digits, min_digits;
   unsigned long long mag;
   if (!dst || dst_len < 0) return;
   parse_edit_descriptor_s(fmt, &kind, &width, &prec, &exp_digits, &min_digits);
   mag = value < 0 ? (unsigned long long) (-(value + 1)) + 1ULL : (unsigned long long) value;
   snprintf(field, sizeof(field), "%s%0*llu", value < 0 ? "-" : "", min_digits > 0 ? min_digits : 1, mag);
   if (min_digits == 0 && prec == 0 && value == 0) field[0] = '\0';  /* Iw.0 of zero is blank */
   store_edited_field_s(dst, dst_len, field, width);
}


int verify_s(const char *s, const char *set) {
   /* Return the 1-based location of the first character not in set. */
   if (!s || !set) return 0;
   for (int i = 0; s[i] != '\0'; ++i) {
      if (!strchr(set, s[i])) return i + 1;
   }
   return 0;
}


const char *achar_s(int code) {
   /* Build a one-character string from an integer code. */
   char *out = tmp_str_buf(1u);
   out[0] = (char) (unsigned char) code;
   out[1] = '\0';
   return out;
}


int iachar_s(const char *s) {
   /* Return the code of the first character, or zero for empty input. */
   return (s && s[0] != '\0') ? (int) ((unsigned char) s[0]) : 0;
}


int getcwd_s(char *dst, int len) {
   /* Fill a fixed-length CHARACTER target with the current working directory. */
   char *cwd = NULL;
   if (!dst || len < 0) return -1;
#ifdef _WIN32
   cwd = _getcwd(NULL, 0);
#else
   cwd = getcwd(NULL, 0);
#endif
   if (!cwd) {
      assign_str(dst, len, "");
      return -1;
   }
   assign_str(dst, len, cwd);
   free(cwd);
   return 0;
}


void pause_s(const char *msg) {
   /* Implement legacy PAUSE by prompting and waiting for one input record. */
   char buf[8];
   if (msg && *msg) fprintf(stdout, "%s\n", msg);
   fprintf(stdout, "PAUSE: press Enter to continue\n");
   fflush(stdout);
   (void) fgets(buf, (int) sizeof(buf), stdin);
}


void set_command_args_s(int argc, char **argv) {
   /* Record argc/argv so any translated procedure can query command arguments. */
   saved_argc = argc;
   saved_argv = argv;
}


static int get_command_text_len_s(void) {
   int total = 0;
   if (saved_argc <= 0 || saved_argv == NULL) return 0;
   for (int i = 0; i < saved_argc; ++i) {
      const char *arg = saved_argv[i] ? saved_argv[i] : "";
      total += (int) strlen(arg);
      if (i + 1 < saved_argc) total += 1;
   }
   return total;
}


int get_command_length_s(void) {
   /* Return the total command-line length seen by GET_COMMAND. */
   return get_command_text_len_s();
}


void get_command_s(char *dst, int len) {
   /* Copy the full command line into a fixed-length CHARACTER target. */
   int pos = 0;
   if (!dst || len < 0) return;
   assign_str(dst, len, "");
   if (saved_argc <= 0 || saved_argv == NULL) return;
   for (int i = 0; i < saved_argc && pos < len; ++i) {
      const char *arg = saved_argv[i] ? saved_argv[i] : "";
      while (*arg && pos < len) dst[pos++] = *arg++;
      if (i + 1 < saved_argc && pos < len) dst[pos++] = ' ';
   }
}


int command_argument_count_s(void) {
   /* Fortran excludes argv[0] from command_argument_count(). */
   return saved_argc > 0 ? (saved_argc - 1) : 0;
}


void get_command_argument_s(int idx, char *dst, int len) {
   /* Copy argv[idx] into a fixed-length CHARACTER target. */
   if (!dst || len < 0) return;
   if (idx >= 0 && idx < saved_argc && saved_argv != NULL) assign_str(dst, len, saved_argv[idx]);
   else assign_str(dst, len, "");
}


void get_command_argument_full_s(int idx, char *dst, int len, int *len_out, int *status_out) {
   /* Copy argv[idx] and report effective length/status like GET_COMMAND_ARGUMENT. */
   const char *src = "";
   int status = 0;
   int arg_len = 0;
   if (idx >= 0 && idx < saved_argc && saved_argv != NULL) {
      src = saved_argv[idx] ? saved_argv[idx] : "";
      arg_len = (int) strlen(src);
      if (dst && len >= 0 && arg_len > len) status = -1;
   } else {
      status = 1;
   }
   if (dst && len >= 0) assign_str(dst, len, src);
   if (len_out) *len_out = arg_len;
   if (status_out) *status_out = status;
}


void get_environment_variable_s(const char *name, char *dst, int len) {
   /* Copy an environment variable into a fixed-length CHARACTER target. */
   get_environment_variable_full_s(name, dst, len, NULL, NULL);
}


void get_environment_variable_full_s(const char *name, char *dst, int len, int *len_out, int *status_out) {
   /* Copy an environment variable and report effective length/status like GET_ENVIRONMENT_VARIABLE. */
   const char *src = "";
   int status = 0;
   int value_len = 0;
   const char *env = getenv(trim_s(name ? name : ""));
   if (env != NULL) {
      src = env;
      value_len = (int) strlen(src);
      if (dst && len >= 0 && value_len > len) status = -1;
   } else {
      status = 1;
   }
   if (dst && len >= 0) assign_str(dst, len, src);
   if (len_out) *len_out = value_len;
   if (status_out) *status_out = status;
}


const char *compiler_version_s(void) {
   /* Report the translated-C compiler family in a stable xf2c-specific string. */
#ifdef __clang__
   return "xf2c via clang";
#elif defined(__GNUC__)
   return "xf2c via gcc";
#else
   return "xf2c via c";
#endif
}


const char *compiler_options_s(void) {
   /* Keep this conservative: report the C compiler family, not guessed Fortran flags. */
#ifdef __clang__
   return "via clang";
#elif defined(__GNUC__)
   return "via gcc";
#else
   return "";
#endif
}


void date_and_time_s(char *date, int date_len, char *time_s, int time_len, char *zone, int zone_len, int *values, int nvalues) {
   /* Fill DATE_AND_TIME outputs from the current local wall clock. */
   time_t secs;
   struct tm local_tm;
   int msec = 0;
   int offset_min = 0;
   char buf[32];
#ifdef _WIN32
   SYSTEMTIME st;
   TIME_ZONE_INFORMATION tzi;
   DWORD tzid;
   GetLocalTime(&st);
   memset(&local_tm, 0, sizeof(local_tm));
   local_tm.tm_year = st.wYear - 1900;
   local_tm.tm_mon = st.wMonth - 1;
   local_tm.tm_mday = st.wDay;
   local_tm.tm_hour = st.wHour;
   local_tm.tm_min = st.wMinute;
   local_tm.tm_sec = st.wSecond;
   msec = st.wMilliseconds;
   tzid = GetTimeZoneInformation(&tzi);
   offset_min = -(int) tzi.Bias;
   if (tzid == TIME_ZONE_ID_STANDARD) offset_min -= (int) tzi.StandardBias;
   else if (tzid == TIME_ZONE_ID_DAYLIGHT) offset_min -= (int) tzi.DaylightBias;
#else
#if defined(TIME_UTC)
   {
      struct timespec ts;
   if (timespec_get(&ts, TIME_UTC) == TIME_UTC) {
      secs = ts.tv_sec;
      msec = (int) (ts.tv_nsec / 1000000L);
   } else {
      secs = time(NULL);
   }
   }
#else
   secs = time(NULL);
#endif
   localtime_r(&secs, &local_tm);
   {
      struct tm utc_tm;
      gmtime_r(&secs, &utc_tm);
      time_t local_epoch = mktime(&local_tm);
      time_t utc_as_local_epoch = mktime(&utc_tm);
      offset_min = (int) ((local_epoch - utc_as_local_epoch) / 60);
   }
#endif
   if (date) {
      snprintf(buf, sizeof(buf), "%04d%02d%02d",
               local_tm.tm_year + 1900, local_tm.tm_mon + 1, local_tm.tm_mday);
      assign_str(date, date_len, buf);
   }
   if (time_s) {
      snprintf(buf, sizeof(buf), "%02d%02d%02d.%03d",
               local_tm.tm_hour, local_tm.tm_min, local_tm.tm_sec, msec);
      assign_str(time_s, time_len, buf);
   }
   if (zone) {
      int off = offset_min;
      char sign = '+';
      if (off < 0) {
         sign = '-';
         off = -off;
      }
      snprintf(buf, sizeof(buf), "%c%02d%02d", sign, off / 60, off % 60);
      assign_str(zone, zone_len, buf);
   }
   if (values && nvalues > 0) {
      int vals[8] = {
         local_tm.tm_year + 1900,
         local_tm.tm_mon + 1,
         local_tm.tm_mday,
         offset_min,
         local_tm.tm_hour,
         local_tm.tm_min,
         local_tm.tm_sec,
         msec,
      };
      int ncopy = nvalues < 8 ? nvalues : 8;
      for (int i = 0; i < ncopy; ++i) values[i] = vals[i];
   }
}


double cpu_time_s(void) {
   return ((double) clock()) / ((double) CLOCKS_PER_SEC);
}


int64_t system_clock_count_s(void) {
   uint64_t tick_ms = 0;
#ifdef _WIN32
   tick_ms = (uint64_t) GetTickCount64();
#else
   struct timespec ts;
#if defined(CLOCK_MONOTONIC)
   if (clock_gettime(CLOCK_MONOTONIC, &ts) == 0) {
      tick_ms = (uint64_t) ts.tv_sec * 1000u + (uint64_t) (ts.tv_nsec / 1000000L);
   } else
#endif
   {
      time_t secs = time(NULL);
      tick_ms = (uint64_t) secs * 1000u;
   }
#endif
   return (int64_t) (tick_ms % ((uint64_t) INT_MAX + 1u));
}


int64_t system_clock_count_rate_s(void) {
   return 1000;
}


int64_t system_clock_count_max_s(void) {
   return INT_MAX;
}


static FILE *unit_files[1000] = {0};
static char unit_names[1000][4097] = {{0}};
static char unit_access[1000][32] = {{0}};
static char unit_form[1000][32] = {{0}};
static char unit_action[1000][32] = {{0}};
static const char *skip_space_s(const char *s);
int read_words_after_int_s(const char *s, int nw, char **words);


static FILE *unit_get(int unit) {
   /* Look up the FILE* currently associated with a logical unit number. */
   if (unit >= 0 && unit < 1000) return unit_files[unit];
   return NULL;
}


int alloc_unit(void) {
   /* Pick the first unused logical unit number in a simple fixed table. */
   for (int unit = 10; unit < 1000; ++unit) {
      if (!unit_files[unit]) return unit;
   }
   return -1;
}


int open_unit(int unit, const char *file, const char *action, const char *status) {
   /* Open a file and bind it to a simple logical-unit table entry. */
   const char *mode = "r";
   const char *action_meta = "READ";
   const char *access_meta = "SEQUENTIAL";
   const char *form_meta = "FORMATTED";
   if (action && strcmp(action, "write") == 0) mode = "w";
   else if (action && strcmp(action, "read") == 0) mode = "r";
   else if (action && strcmp(action, "readwrite") == 0) mode = "w+b";
   else if (status && strcmp(status, "replace") == 0) mode = "w";
   if (action && strcmp(action, "write") == 0) action_meta = "WRITE";
   else if (action && strcmp(action, "readwrite") == 0) action_meta = "READWRITE";
   FILE *fp = NULL;
   if ((!file || !*file) && status && strcmp(status, "scratch") == 0) fp = tmpfile();
   else fp = fopen(file, mode);
   if (!fp) return 1;
   if (unit >= 0 && unit < 1000) {
      unit_files[unit] = fp;
      assign_str(unit_names[unit], 4096, file ? file : "");
      assign_str(unit_access[unit], 31, access_meta);
      assign_str(unit_form[unit], 31, form_meta);
      assign_str(unit_action[unit], 31, action_meta);
   }
   return 0;
}


int close_unit(int unit) {
   /* Close the file currently associated with a logical unit number. */
   FILE *fp = unit_get(unit);
   if (!fp) return 1;
   fclose(fp);
   if (unit >= 0 && unit < 1000) {
      unit_files[unit] = NULL;
      unit_names[unit][0] = '\0';
      unit_access[unit][0] = '\0';
      unit_form[unit][0] = '\0';
      unit_action[unit][0] = '\0';
   }
   return 0;
}

int xf2c_close_unit(int unit) {
   return close_unit(unit);
}


int inquire_file_info(const char *file, int *exist_out, int *opened_out, char *name_out, int name_len) {
   /* Inquire by file name for existence, opened status, and simple canonical name. */
   const char *file_use = file ? file : "";
   FILE *fp = NULL;
   int opened = 0;
   if (exist_out) *exist_out = 0;
   if (opened_out) *opened_out = 0;
   if (name_out && name_len >= 0) assign_str(name_out, name_len, "");
   if (*file_use) {
      fp = fopen(file_use, "rb");
      if (fp) {
         if (exist_out) *exist_out = 1;
         fclose(fp);
      }
   }
   for (int unit = 0; unit < 1000; ++unit) {
      if (!unit_files[unit]) continue;
      if (strcmp(trim_s(unit_names[unit]), trim_s(file_use)) == 0) {
         opened = 1;
         if (exist_out) *exist_out = 1;
         break;
      }
   }
   if (opened_out) *opened_out = opened;
   if (name_out && name_len >= 0 && *file_use) assign_str(name_out, name_len, file_use);
   return 0;
}


int inquire_unit_info(int unit, int *opened_out, char *name_out, int name_len, char *access_out, int access_len, char *form_out, int form_len, char *action_out, int action_len) {
   /* Inquire by logical unit for opened status and stored metadata. */
   int opened = (unit >= 0 && unit < 1000 && unit_files[unit] != NULL) ? 1 : 0;
   if (opened_out) *opened_out = opened;
   if (name_out && name_len >= 0) assign_str(name_out, name_len, opened ? unit_names[unit] : "");
   if (access_out && access_len >= 0) assign_str(access_out, access_len, opened ? unit_access[unit] : "");
   if (form_out && form_len >= 0) assign_str(form_out, form_len, opened ? unit_form[unit] : "");
   if (action_out && action_len >= 0) assign_str(action_out, action_len, opened ? unit_action[unit] : "");
   return 0;
}

void print_list_directed_real64(const char *prefix, double x, int newline, int general) {
    const char *p = prefix ? prefix : "";
    if (isnan(x)) {
        printf("%sNaN", p);
    } else if (isinf(x)) {
        printf("%s%sInf", p, x < 0.0 ? "-" : "");
    } else if (general) {
        printf("%s%.17g", p, x);
    } else {
        /* Twelve significant digits, like the translator's own printf of
           plain real variables. "%13.6f" printed 0.1000000001 as 0.100000
           and any value below 5e-7 as zero. */
        printf("%s%.12g", p, x);
    }
    if (newline) {
        printf("\n");
    }
}


int rewind_unit(int unit) {
   /* Reposition an open logical unit to the beginning of the file. */
   FILE *fp = unit_get(unit);
   if (!fp) return 1;
   return fseek(fp, 0L, SEEK_SET) == 0 ? 0 : 1;
}


int backspace_unit(int unit) {
   /* Reposition an open logical unit to the start of the previous text record. */
   FILE *fp = unit_get(unit);
   long pos;
   if (!fp) return 1;
   pos = ftell(fp);
   if (pos < 0) return 1;
   if (pos == 0) return 0;
   while (pos > 0) {
      int ch;
      --pos;
      if (fseek(fp, pos, SEEK_SET) != 0) return 1;
      ch = fgetc(fp);
      if (ch == '\n' || ch == '\r') continue;
      break;
   }
   while (pos > 0) {
      int ch;
      --pos;
      if (fseek(fp, pos, SEEK_SET) != 0) return 1;
      ch = fgetc(fp);
      if (ch == '\n' || ch == '\r') {
         ++pos;
         break;
      }
   }
   return fseek(fp, pos, SEEK_SET) == 0 ? 0 : 1;
}


int write_bytes_unit(int unit, long pos1, const void *buf, size_t elem_size, int count) {
   /* Write raw stream bytes at the current file position or a 1-based stream POS. */
   FILE *fp = unit_get(unit);
   if (!fp || (!buf && count > 0) || elem_size == 0 || count < 0) return 1;
   if (pos1 > 0 && fseek(fp, pos1 - 1, SEEK_SET) != 0) return 1;
   return fwrite(buf, elem_size, (size_t) count, fp) == (size_t) count ? 0 : 1;
}


int read_bytes_unit(int unit, long pos1, void *buf, size_t elem_size, int count) {
   /* Read raw stream bytes at the current file position or a 1-based stream POS. */
   FILE *fp = unit_get(unit);
   if (!fp || (!buf && count > 0) || elem_size == 0 || count < 0) return 1;
   if (pos1 > 0 && fseek(fp, pos1 - 1, SEEK_SET) != 0) return 1;
   return fread(buf, elem_size, (size_t) count, fp) == (size_t) count ? 0 : 1;
}


void write_a(int unit, const char *s) {
   /* Write one character record with a trailing newline. */
   FILE *fp = unit_get(unit);
   if (!fp) return;
   fprintf(fp, "%s\n", s ? s : "");
}


void write_i0_then_words(int unit, int iv, int n, const char *const *words) {
   /* Write i0 followed by n space-separated character items and a newline. */
   FILE *fp = unit_get(unit);
   if (!fp || (n > 0 && !words)) return;
   fprintf(fp, "%d", iv);
   for (int i = 0; i < n; ++i) {
      fprintf(fp, " %s", words[i] ? words[i] : "");
   }
   fputc('\n', fp);
}


int write_words_unit(int unit, int n, const char *const *words) {
   /* Write n space-separated character items and a newline. */
   FILE *fp = unit_get(unit);
   if (!fp || (n > 0 && !words)) return 1;
   for (int i = 0; i < n; ++i) {
      if (i > 0) fputc(' ', fp);
      if (fprintf(fp, "%s", words[i] ? words[i] : "") < 0) return 1;
   }
   return fputc('\n', fp) == EOF ? 1 : 0;
}


int write_int_float_record(int unit, int iw, int fw, int fd, int iv, double rv) {
   /* Write one formatted INTEGER/REAL text record with explicit field widths. */
   FILE *fp = unit_get(unit);
   if (!fp) return 1;
   return fprintf(fp, "%*d %*.*f\n", iw, iv, fw, fd, rv) < 0 ? 1 : 0;
}


int write_first_int_unit(int unit, int v) {
   /* Write one list-directed INTEGER item to an external unit. */
   FILE *fp = unit_get(unit);
   if (!fp) return 1;
   return fprintf(fp, "%d\n", v) < 0 ? 1 : 0;
}


int write_first_float_unit(int unit, float v) {
   /* Write one list-directed REAL item to an external unit. */
   FILE *fp = unit_get(unit);
   if (!fp) return 1;
   return fprintf(fp, "%.8g\n", v) < 0 ? 1 : 0;
}


int write_first_double_unit(int unit, double v) {
   /* Write one list-directed DOUBLE PRECISION item to an external unit. */
   FILE *fp = unit_get(unit);
   if (!fp) return 1;
   return fprintf(fp, "%.17g\n", v) < 0 ? 1 : 0;
}


int read_a(int unit, char *buf, int len) {
   /* Read one character record and blank-pad the destination buffer. */
   FILE *fp = unit_get(unit);
   if (!fp || !buf || len < 0) return 1;
   for (int i = 0; i < len; ++i) buf[i] = ' ';
   buf[len] = '\0';
   if (!fgets(buf, len + 1, fp)) return 1;
   int n = (int) strlen(buf);
   while (n > 0 && (buf[n - 1] == '\n' || buf[n - 1] == '\r')) buf[--n] = '\0';
   for (int i = n; i < len; ++i) buf[i] = ' ';
   buf[len] = '\0';
   return 0;
}


int read_a_stdin(char *buf, int len) {
   /* Read one character record from stdin and blank-pad the destination buffer. */
   if (!buf || len < 0) return 1;
   for (int i = 0; i < len; ++i) buf[i] = ' ';
   buf[len] = '\0';
   if (!fgets(buf, len + 1, stdin)) return 1;
   {
      int n = (int) strlen(buf);
      while (n > 0 && (buf[n - 1] == '\n' || buf[n - 1] == '\r')) buf[--n] = '\0';
      for (int i = n; i < len; ++i) buf[i] = ' ';
      buf[len] = '\0';
   }
   return 0;
}


int skip_record_unit(int unit) {
   /* Read and discard one text record from an external unit. */
   FILE *fp = unit_get(unit);
   int ch;
   if (!fp) return 1;
   ch = fgetc(fp);
   if (ch == EOF) return 1;
   while (ch != EOF && ch != '\n') ch = fgetc(fp);
   return 0;
}


int read_int_float_record(int unit, int *iv, float *rv) {
   /* Read one whitespace-separated INTEGER/REAL text record. */
   char buf[256];
   int itmp;
   float rtmp;
   FILE *fp = unit_get(unit);
   if (!fp || !iv || !rv) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   if (sscanf(buf, "%d%f", &itmp, &rtmp) != 2) return 1;
   *iv = itmp;
   *rv = rtmp;
   return 0;
}


int read_int_double_record(int unit, int *iv, double *rv) {
   /* Read one whitespace-separated INTEGER/DOUBLE text record. */
   char buf[256];
   int itmp;
   double rtmp;
   FILE *fp = unit_get(unit);
   if (!fp || !iv || !rv) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   if (sscanf(buf, "%d%lf", &itmp, &rtmp) != 2) return 1;
   *iv = itmp;
   *rv = rtmp;
   return 0;
}


int read_first_int_unit(int unit, int *out) {
   /* Read the leading INTEGER item from an external list-directed record. */
   char buf[256];
   FILE *fp = unit_get(unit);
   if (!fp || !out) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   return read_first_int_s(buf, out);
}


int read_first_float_unit(int unit, float *out) {
   /* Read the leading REAL item from an external list-directed record. */
   char buf[256];
   FILE *fp = unit_get(unit);
   if (!fp || !out) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   return read_first_float_s(buf, out);
}


int read_first_double_unit(int unit, double *out) {
   /* Read the leading DOUBLE PRECISION item from an external list-directed record. */
   char buf[256];
   FILE *fp = unit_get(unit);
   if (!fp || !out) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   return read_first_double_s(buf, out);
}


int read_first_word_alloc_unit(int unit, char **out) {
   /* Read the leading whitespace-delimited word from an external list-directed record into a heap string. */
   char buf[256];
   FILE *fp = unit_get(unit);
   if (!fp || !out) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   return read_first_word_alloc_s(buf, out);
}

int count_eq_char_scalar_1d(int n, char *const *arr, const char *scalar) {
   int count = 0;
   if (n < 0 || (n > 0 && !arr)) return 0;
   for (int i = 0; i < n; ++i) {
      if (strcmp(trim_s(arr[i]), trim_s(scalar)) == 0) ++count;
   }
   return count;
}

int count_ne_char_scalar_1d(int n, char *const *arr, const char *scalar) {
   int count = 0;
   if (n < 0 || (n > 0 && !arr)) return 0;
   for (int i = 0; i < n; ++i) {
      if (strcmp(trim_s(arr[i]), trim_s(scalar)) != 0) ++count;
   }
   return count;
}

int any_eq_char_scalar_1d(int n, char *const *arr, const char *scalar) {
   if (n < 0 || (n > 0 && !arr)) return 0;
   for (int i = 0; i < n; ++i) {
      if (strcmp(trim_s(arr[i]), trim_s(scalar)) == 0) return 1;
   }
   return 0;
}

int any_ne_char_scalar_1d(int n, char *const *arr, const char *scalar) {
   if (n < 0 || (n > 0 && !arr)) return 0;
   for (int i = 0; i < n; ++i) {
      if (strcmp(trim_s(arr[i]), trim_s(scalar)) != 0) return 1;
   }
   return 0;
}

int all_eq_char_scalar_1d(int n, char *const *arr, const char *scalar) {
   if (n < 0 || (n > 0 && !arr)) return 0;
   for (int i = 0; i < n; ++i) {
      if (strcmp(trim_s(arr[i]), trim_s(scalar)) != 0) return 0;
   }
   return 1;
}

int all_ne_char_scalar_1d(int n, char *const *arr, const char *scalar) {
   if (n < 0 || (n > 0 && !arr)) return 0;
   for (int i = 0; i < n; ++i) {
      if (strcmp(trim_s(arr[i]), trim_s(scalar)) == 0) return 0;
   }
   return 1;
}


static const char *skip_list_delims_s(const char *s) {
   while (s && *s != '\0') {
      unsigned char ch = (unsigned char) *s;
      if (isspace(ch) || ch == ',') {
         ++s;
         continue;
      }
      break;
   }
   return s;
}


int read_ints_unit(int unit, int n, int *out) {
   char buf[8192];
   FILE *fp = unit_get(unit);
   const char *src;
   if (!fp || n < 0 || (n > 0 && !out)) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   src = buf;
   for (int i = 0; i < n; ++i) {
      char *end = NULL;
      long v;
      src = skip_list_delims_s(src);
      if (!src || *src == '\0') return 1;
      v = strtol(src, &end, 10);
      if (end == src) return 1;
      out[i] = (int) v;
      src = end;
   }
   src = skip_list_delims_s(src);
   return (src && *src == '\0') ? 0 : 1;
}


int read_floats_unit(int unit, int n, float *out) {
   char buf[8192];
   FILE *fp = unit_get(unit);
   const char *src;
   if (!fp || n < 0 || (n > 0 && !out)) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   src = buf;
   for (int i = 0; i < n; ++i) {
      char *end = NULL;
      float v;
      src = skip_list_delims_s(src);
      if (!src || *src == '\0') return 1;
      v = strtof(src, &end);
      if (end == src) return 1;
      out[i] = v;
      src = end;
   }
   src = skip_list_delims_s(src);
   return (src && *src == '\0') ? 0 : 1;
}


int read_doubles_unit(int unit, int n, double *out) {
   char buf[8192];
   FILE *fp = unit_get(unit);
   const char *src;
   if (!fp || n < 0 || (n > 0 && !out)) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   src = buf;
   for (int i = 0; i < n; ++i) {
      char *end = NULL;
      double v;
      src = skip_list_delims_s(src);
      if (!src || *src == '\0') return 1;
      v = strtod(src, &end);
      if (end == src) return 1;
      out[i] = v;
      src = end;
   }
   src = skip_list_delims_s(src);
   return (src && *src == '\0') ? 0 : 1;
}


int read_words_unit(int unit, int nw, char **words) {
   /* Read one external list-directed record as nw whitespace-delimited words. */
   char buf[8192];
   FILE *fp = unit_get(unit);
   const char *src;
   if (!fp || nw < 0 || (nw > 0 && !words)) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   src = skip_space_s(buf);
   for (int i = 0; i < nw; ++i) {
      const char *start;
      size_t len;
      src = skip_space_s(src);
      if (!src || *src == '\0') return 1;
      start = src;
      while (*src != '\0' && !isspace((unsigned char) *src)) ++src;
      len = (size_t) (src - start);
      if (len == 0) return 1;
      if (words[i]) free(words[i]);
      words[i] = (char *) malloc(len + 1);
      if (!words[i]) return 1;
      memcpy(words[i], start, len);
      words[i][len] = '\0';
   }
   src = skip_space_s(src);
   return (src && *src == '\0') ? 0 : 1;
}


int read_words_after_int_unit(int unit, int nw, char **words) {
   /* Read one external list-directed record containing an initial count followed by nw words. */
   char buf[8192];
   FILE *fp = unit_get(unit);
   if (!fp || nw < 0 || (nw > 0 && !words)) return 1;
   if (!fgets(buf, (int) sizeof(buf), fp)) return 1;
   return read_words_after_int_s(buf, nw, words);
}


static const char *skip_space_s(const char *s) {
   /* Advance past leading ASCII whitespace for internal reads. */
   while (s && *s != '\0' && (*s == ' ' || *s == '\t' || *s == '\r' || *s == '\n' || *s == '\f' || *s == '\v')) {
      ++s;
   }
   return s;
}


int read_int_s(const char *s, int *out) {
   /* Parse a scalar INTEGER from an internal character buffer. */
   char *end = NULL;
   long v;
   const char *src = skip_space_s(s);
   if (!src || !out || *src == '\0') return 1;
   v = strtol(src, &end, 10);
   if (end == src) return 1;
   end = (char *) skip_space_s(end);
   if (*end != '\0') return 1;
   *out = (int) v;
   return 0;
}


int read_first_int_s(const char *s, int *out) {
   /* Parse the leading INTEGER item from an internal list-directed record. */
   char *end = NULL;
   long v;
   const char *src = skip_space_s(s);
   if (!src || !out || *src == '\0') return 1;
   v = strtol(src, &end, 10);
   if (end == src) return 1;
   *out = (int) v;
   return 0;
}


int read_float_s(const char *s, float *out) {
   /* Parse a scalar REAL from an internal character buffer. */
   char *end = NULL;
   float v;
   const char *src = skip_space_s(s);
   if (!src || !out || *src == '\0') return 1;
   v = strtof(src, &end);
   if (end == src) return 1;
   end = (char *) skip_space_s(end);
   if (*end != '\0') return 1;
   *out = v;
   return 0;
}


int read_first_float_s(const char *s, float *out) {
   /* Parse the leading REAL item from an internal list-directed record. */
   char *end = NULL;
   float v;
   const char *src = skip_space_s(s);
   if (!src || !out || *src == '\0') return 1;
   v = strtof(src, &end);
   if (end == src) return 1;
   *out = v;
   return 0;
}


int read_double_s(const char *s, double *out) {
   /* Parse a scalar DOUBLE PRECISION value from an internal character buffer. */
   char *end = NULL;
   double v;
   const char *src = skip_space_s(s);
   if (!src || !out || *src == '\0') return 1;
   v = strtod(src, &end);
   if (end == src) return 1;
   end = (char *) skip_space_s(end);
   if (*end != '\0') return 1;
   *out = v;
   return 0;
}


int read_first_double_s(const char *s, double *out) {
   /* Parse the leading DOUBLE PRECISION item from an internal list-directed record. */
   char *end = NULL;
   double v;
   const char *src = skip_space_s(s);
   if (!src || !out || *src == '\0') return 1;
   v = strtod(src, &end);
   if (end == src) return 1;
   *out = v;
   return 0;
}


int read_first_word_s(const char *s, char *out, int len) {
   /* Parse the leading whitespace-delimited word from an internal list-directed record. */
   const char *src = skip_space_s(s);
   const char *start = NULL;
   size_t ncopy;
   if (!src || !out || len < 0 || *src == '\0') return 1;
   start = src;
   while (*src != '\0' && !isspace((unsigned char) *src)) ++src;
   ncopy = (size_t) (src - start);
   if ((int) ncopy > len) ncopy = (size_t) len;
   if (len > 0) {
      memset(out, ' ', (size_t) len);
      memcpy(out, start, ncopy);
   }
   out[len] = '\0';
   return 0;
}


int read_first_word_alloc_s(const char *s, char **out) {
   /* Parse the leading whitespace-delimited word from an internal list-directed record into a heap string. */
   const char *src = skip_space_s(s);
   const char *start = NULL;
   size_t ncopy;
   char *tmp = NULL;
   if (!src || !out || *src == '\0') return 1;
   start = src;
   while (*src != '\0' && !isspace((unsigned char) *src)) ++src;
   ncopy = (size_t) (src - start);
   tmp = (char*) malloc(ncopy + 1);
   if (!tmp && ncopy > 0) return 1;
   if (ncopy > 0) memcpy(tmp, start, ncopy);
   tmp[ncopy] = '\0';
   assign_str_alloc(out, tmp);
   free(tmp);
   return 0;
}


int read_words_after_int_s(const char *s, int nw, char **words) {
   /* Parse an initial count followed by nw whitespace-delimited words. */
   char *end = NULL;
   long v;
   const char *src = skip_space_s(s);
   if (!src || nw < 0 || (nw > 0 && !words) || *src == '\0') return 1;
   v = strtol(src, &end, 10);
   if (end == src || (int) v != nw) return 1;
   src = end;
   for (int i = 0; i < nw; ++i) {
      const char *start = NULL;
      size_t len = 0;
      src = skip_space_s(src);
      if (!src || *src == '\0') return 1;
      start = src;
      while (*src != '\0' && !isspace((unsigned char) *src)) ++src;
      len = (size_t) (src - start);
      if (len == 0) return 1;
      if (words[i]) free(words[i]);
      words[i] = (char *) malloc(len + 1);
      if (!words[i]) return 1;
      memcpy(words[i], start, len);
      words[i][len] = '\0';
   }
   src = skip_space_s(src);
   return (src && *src == '\0') ? 0 : 1;
}


int count_fields(const char *line) {
   /* Count comma-separated fields in a trimmed input line. */
   int nfields = 1;
   int lt = len_trim_s(line);
   for (int i = 1; i <= lt; ++i) {
      if (strcmp(substr_s(line, i, i), ",") == 0) ++nfields;
   }
   return nfields;
}


void split_csv_line(const char *line, int n, char **fields) {
   /* Split a trimmed CSV line on commas into a fixed output field array. */
   int lt = len_trim_s(line);
   int i0 = 1;
   int k = 1;
   for (int i_fill = 0; i_fill < n; ++i_fill) {
      assign_str_alloc(&fields[i_fill], "");
   }
   for (int i = 1; i <= lt; ++i) {
      if (strcmp(substr_s(line, i, i), ",") == 0) {
         if (k <= n) assign_str_alloc(&fields[k - 1], adjustl_s(substr_s(line, i0, i - 1)));
         ++k;
         i0 = i + 1;
      }
   }
   if (k <= n) assign_str_alloc(&fields[k - 1], adjustl_s(substr_s(line, i0, lt)));
}


void fill_rand_1d_float(int n, float *x) {
   /* Fill a 1D REAL array with uniform pseudo-random values in [0, 1]. */
   for (int i = 0; i < n; ++i) x[i] = (float) rand() / (float) RAND_MAX;
}


void fill_rand_1d_double(int n, double *x) {
   /* Fill a 1D DOUBLE PRECISION array with uniform pseudo-random values in [0, 1]. */
   for (int i = 0; i < n; ++i) x[i] = (double) rand() / (double) RAND_MAX;
}


static uint64_t mt_state[312] = {0};
static int mt_index = 313;
static void mt_seed_default(void);

void rng_seed(int64_t seed) {
   /* Seed the shared MT19937-64 generator with one integer seed. */
   mt_state[0] = (uint64_t) seed;
   for (mt_index = 1; mt_index < 312; ++mt_index) {
      mt_state[mt_index] = UINT64_C(6364136223846793005) *
                           (mt_state[mt_index - 1] ^ (mt_state[mt_index - 1] >> 62)) +
                           (uint64_t) mt_index;
   }
}


void rng_seed_vector(int n, const int64_t *seed) {
   /* Seed the shared MT19937-64 generator from an integer seed vector. */
   static const uint64_t c1 = UINT64_C(3935559000370003845);
   static const uint64_t c2 = UINT64_C(2862933555777941757);
   int i;
   int j;
   int k;
   int kk;

   if (!seed || n <= 0) {
      mt_seed_default();
      return;
   }

   rng_seed((int64_t) 19650218);
   i = 1;
   j = 0;
   k = (312 > n) ? 312 : n;

   for (kk = 0; kk < k; ++kk) {
      mt_state[i] = (mt_state[i] ^
                     (c1 * (mt_state[i - 1] ^ (mt_state[i - 1] >> 62)))) +
                    (uint64_t) seed[j] + (uint64_t) j;
      ++i;
      ++j;
      if (i >= 312) {
         mt_state[0] = mt_state[311];
         i = 1;
      }
      if (j >= n) j = 0;
   }

   for (kk = 0; kk < 311; ++kk) {
      mt_state[i] = (mt_state[i] ^
                     (c2 * (mt_state[i - 1] ^ (mt_state[i - 1] >> 62)))) -
                    (uint64_t) i;
      ++i;
      if (i >= 312) {
         mt_state[0] = mt_state[311];
         i = 1;
      }
   }

   mt_state[0] = UINT64_C(1) << 63;
   mt_index = 312;
}


static void mt_seed_default(void) {
   /* Seed the shared MT19937-64 generator with the original default seed. */
   rng_seed((int64_t) 5489);
}


static uint64_t mt_genrand64_int64(void) {
   /* Generate one 64-bit MT19937 output word. */
   static const uint64_t matrix_a = UINT64_C(0xB5026F5AA96619E9);
   static const uint64_t um = UINT64_C(0xFFFFFFFF80000000);
   static const uint64_t lm = UINT64_C(0x7FFFFFFF);
   static const uint64_t mag01[2] = {UINT64_C(0), matrix_a};
   uint64_t x;
   int i;

   if (mt_index >= 312) {
      if (mt_index == 313) mt_seed_default();

      for (i = 0; i < 312 - 156; ++i) {
         x = (mt_state[i] & um) | (mt_state[i + 1] & lm);
         mt_state[i] = mt_state[i + 156] ^ (x >> 1) ^ mag01[(int) (x & UINT64_C(1))];
      }
      for (; i < 311; ++i) {
         x = (mt_state[i] & um) | (mt_state[i + 1] & lm);
         mt_state[i] = mt_state[i + (156 - 312)] ^ (x >> 1) ^ mag01[(int) (x & UINT64_C(1))];
      }
      x = (mt_state[311] & um) | (mt_state[0] & lm);
      mt_state[311] = mt_state[155] ^ (x >> 1) ^ mag01[(int) (x & UINT64_C(1))];

      mt_index = 0;
   }

   x = mt_state[mt_index++];
   x ^= (x >> 29) & UINT64_C(0x5555555555555555);
   x ^= (x << 17) & UINT64_C(0x71D67FFFEDA60000);
   x ^= (x << 37) & UINT64_C(0xFFF7EEE000000000);
   x ^= (x >> 43);
   return x;
}


double runif(void) {
   /* Return one reproducible uniform variate in [0, 1). */
   return (double) (mt_genrand64_int64() >> 11) * (1.0 / 9007199254740992.0);
}


double *runif_1d(int n) {
   /* Allocate and return a 1D DOUBLE PRECISION array of reproducible MT19937-64 uniforms. */
   double *x;
   int i;

   if (n <= 0) return NULL;
   x = (double *) malloc(sizeof(double) * (size_t) n);
   if (!x) return NULL;
   for (i = 0; i < n; ++i) x[i] = runif();
   return x;
}


void fill_runif_1d(int n, double *x) {
   /* Fill a 1D DOUBLE PRECISION array with reproducible MT19937-64 uniforms. */
   for (int i = 0; i < n; ++i) x[i] = runif();
}


void fill_runif_2d(int n1, int n2, double *x) {
   /* Fill a 2D DOUBLE PRECISION array with reproducible MT19937-64 uniforms. */
   for (int j = 0; j < n2; ++j) {
      for (int i = 0; i < n1; ++i) {
         x[i + n1 * j] = runif();
      }
   }
}


float sum_1d_float(int n, const float *x) {
   /* Sum all elements of a 1D REAL array. */
   float s = 0.0f;
   for (int i = 0; i < n; ++i) s += x[i];
   return s;
}


double sum_1d_double(int n, const double *x) {
   /* Sum all elements of a 1D DOUBLE PRECISION array. */
   double s = 0.0;
   for (int i = 0; i < n; ++i) s += x[i];
   return s;
}


int sum_1d_int(int n, const int *x) {
   /* Sum all elements of a 1D INTEGER array. */
   int s = 0;
   for (int i = 0; i < n; ++i) s += x[i];
   return s;
}


float product_1d_float(int n, const float *x) {
   /* Multiply all elements of a 1D REAL array. */
   float p = 1.0f;
   for (int i = 0; i < n; ++i) p *= x[i];
   return p;
}


double product_1d_double(int n, const double *x) {
   /* Multiply all elements of a 1D DOUBLE PRECISION array. */
   double p = 1.0;
   for (int i = 0; i < n; ++i) p *= x[i];
   return p;
}


int product_1d_int(int n, const int *x) {
   /* Multiply all elements of a 1D INTEGER array. */
   int p = 1;
   for (int i = 0; i < n; ++i) p *= x[i];
   return p;
}


float minval_1d_float(int n, const float *x) {
   /* Return the smallest element of a 1D REAL array. */
   if (n <= 0) return 0.0f;
   float m = x[0];
   for (int i = 1; i < n; ++i) if (x[i] < m) m = x[i];
   return m;
}


double minval_1d_double(int n, const double *x) {
   /* Return the smallest element of a 1D DOUBLE PRECISION array. */
   if (n <= 0) return 0.0;
   double m = x[0];
   for (int i = 1; i < n; ++i) if (x[i] < m) m = x[i];
   return m;
}


int minval_1d_int(int n, const int *x) {
   /* Return the smallest element of a 1D INTEGER array. */
   if (n <= 0) return 0;
   int m = x[0];
   for (int i = 1; i < n; ++i) if (x[i] < m) m = x[i];
   return m;
}


float maxval_1d_float(int n, const float *x) {
   /* Return the largest element of a 1D REAL array. */
   if (n <= 0) return 0.0f;
   float m = x[0];
   for (int i = 1; i < n; ++i) if (x[i] > m) m = x[i];
   return m;
}


double maxval_1d_double(int n, const double *x) {
   /* Return the largest element of a 1D DOUBLE PRECISION array. */
   if (n <= 0) return 0.0;
   double m = x[0];
   for (int i = 1; i < n; ++i) if (x[i] > m) m = x[i];
   return m;
}


int maxval_1d_int(int n, const int *x) {
   /* Return the largest element of a 1D INTEGER array. */
   if (n <= 0) return 0;
   int m = x[0];
   for (int i = 1; i < n; ++i) if (x[i] > m) m = x[i];
   return m;
}


int count_1d_int(int n, const int *x) {
   /* Count nonzero elements of a 1D LOGICAL/INTEGER mask array. */
   int c = 0;
   for (int i = 0; i < n; ++i) if (x[i]) ++c;
   return c;
}


int any_1d_int(int n, const int *x) {
   /* Return whether any element of a 1D LOGICAL/INTEGER mask is true. */
   for (int i = 0; i < n; ++i) if (x[i]) return 1;
   return 0;
}


int all_1d_int(int n, const int *x) {
   /* Return whether every element of a 1D LOGICAL/INTEGER mask is true. */
   for (int i = 0; i < n; ++i) if (!x[i]) return 0;
   return 1;
}


int any_eq_1d_int(int n, int u, const int *v) {
   /* Return whether any 1D INTEGER/LOGICAL element equals a scalar. */
   for (int i = 0; i < n; ++i) if (u == v[i]) return 1;
   return 0;
}


int any_eq_1d_float(int n, float u, const float *v) {
   /* Return whether any 1D REAL element equals a scalar. */
   for (int i = 0; i < n; ++i) if (u == v[i]) return 1;
   return 0;
}


int any_eq_1d_double(int n, double u, const double *v) {
   /* Return whether any 1D DOUBLE PRECISION element equals a scalar. */
   for (int i = 0; i < n; ++i) if (u == v[i]) return 1;
   return 0;
}


int any_eq_1d_string(int n, const char *u, char *const *v) {
   /* Return whether any 1D CHARACTER element equals a scalar, ignoring trailing blanks. */
   int nu = len_trim_s(u);
   for (int i = 0; i < n; ++i) {
      int nv = len_trim_s(v[i]);
      if (nu == nv && strncmp(u, v[i], (size_t) nu) == 0) return 1;
   }
   return 0;
}


int any_eq_1d_charbuf(int n, int elem_len, const char *u, const char *v) {
   /* Return whether any fixed-length CHARACTER buffer element equals a scalar, ignoring trailing blanks. */
   int nu = len_trim_s(u);
   int stride = elem_len + 1;
   for (int i = 0; i < n; ++i) {
      const char *vi = v + i * stride;
      int nv = len_trim_s(vi);
      if (nu == nv && strncmp(u, vi, (size_t) nu) == 0) return 1;
   }
   return 0;
}


float dot_product_1d_float(int n, const float *x, const float *y) {
   /* Compute the dot product of two 1D REAL arrays. */
   float s = 0.0f;
   for (int i = 0; i < n; ++i) s += x[i] * y[i];
   return s;
}


double dot_product_1d_double(int n, const double *x, const double *y) {
   /* Compute the dot product of two 1D DOUBLE PRECISION arrays. */
   double s = 0.0;
   for (int i = 0; i < n; ++i) s += x[i] * y[i];
   return s;
}


int dot_product_1d_int(int n, const int *x, const int *y) {
   /* Compute the dot product of two 1D INTEGER arrays. */
   int s = 0;
   for (int i = 0; i < n; ++i) s += x[i] * y[i];
   return s;
}
