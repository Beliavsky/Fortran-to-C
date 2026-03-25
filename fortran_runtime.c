#include "fortran_runtime.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static char *tmp_str_buf(size_t need) {
   /* Reuse a small ring of heap buffers for transient string results. */
   static char *buf[8] = {0};
   static size_t cap[8] = {0};
   static int slot = 0;
   int use = slot;
   char *out;
   slot = (slot + 1) % 8;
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


int scan_s(const char *s, const char *set) {
   /* Return the 1-based location of the first character found in set. */
   if (!s || !set) return 0;
   for (int i = 0; s[i] != '\0'; ++i) {
      if (strchr(set, s[i])) return i + 1;
   }
   return 0;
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


static FILE *unit_files[1000] = {0};


static FILE *unit_get(int unit) {
   /* Look up the FILE* currently associated with a logical unit number. */
   if (unit >= 0 && unit < 1000) return unit_files[unit];
   return NULL;
}


int open_unit(int unit, const char *file, const char *action, const char *status) {
   /* Open a file and bind it to a simple logical-unit table entry. */
   const char *mode = "r";
   if (action && strcmp(action, "write") == 0) mode = "w";
   else if (action && strcmp(action, "read") == 0) mode = "r";
   else if (status && strcmp(status, "replace") == 0) mode = "w";
   FILE *fp = fopen(file, mode);
   if (!fp) return 1;
   if (unit >= 0 && unit < 1000) unit_files[unit] = fp;
   return 0;
}


int close_unit(int unit) {
   /* Close the file currently associated with a logical unit number. */
   FILE *fp = unit_get(unit);
   if (!fp) return 1;
   fclose(fp);
   if (unit >= 0 && unit < 1000) unit_files[unit] = NULL;
   return 0;
}


void write_a(int unit, const char *s) {
   /* Write one character record with a trailing newline. */
   FILE *fp = unit_get(unit);
   if (!fp) return;
   fprintf(fp, "%s\n", s ? s : "");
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
