#ifndef FORTRAN_RUNTIME_H
#define FORTRAN_RUNTIME_H

#include <stdint.h>
#include <stddef.h>

int len_trim_s(const char *s); /* Return the length after removing trailing blanks. */
const char *trim_s(const char *s); /* Copy the string without trailing blanks. */
int str_eq_trim_s(const char *a, const char *b); /* Compare strings after trimming trailing blanks. */
int str_cmp_trim_s(const char *a, const char *b); /* strcmp-style comparison after trimming trailing blanks. */
const char *adjustl_s(const char *s); /* Shift leading blanks to the end, preserving total length. */
const char *concat_s2(const char *a, const char *b); /* Concatenate two CHARACTER values into a temporary buffer. */
const char *adjustr_s(const char *s); /* Shift trailing blanks to the front, preserving total length. */
const char *repeat_s(const char *s, int ncopy); /* Concatenate the same source string ncopy times. */
const char *substr_s(const char *s, int lo, int hi); /* Extract a 1-based inclusive substring with Fortran bounds clipping. */
char *copy_str_s(const char *s); /* Make a stable heap copy of a string expression result. */
int index_s(const char *s, const char *sub); /* Return the 1-based position of the first matching substring. */
void assign_str(char *dst, int len, const char *src); /* Assign into a fixed-length CHARACTER target with blank padding. */
void assign_substr(char *dst, int len, int lo, int hi, const char *src); /* Assign into a fixed-length substring slice using Fortran bounds rules. */
void assign_str_alloc(char **dst, const char *src); /* Replace a heap-backed CHARACTER element with a duplicated C string. */
void free_str_array(char **arr, int n); /* Free each heap-backed CHARACTER element and then its pointer array. */
int scan_s(const char *s, const char *set); /* Return the 1-based location of the first character found in set. */
int scan_s_back(const char *s, const char *set); /* Return the 1-based location of the last character found in set. */
int verify_s(const char *s, const char *set); /* Return the 1-based location of the first character not in set. */
void print_fmt_str_s(const char *fmt, const char *value); /* Print one CHARACTER value with a small Fortran format subset. */
void print_fmt_int_s(const char *fmt, int value); /* Print one INTEGER value with a small Fortran format subset. */
void print_fmt_double_s(const char *fmt, double value); /* Print one REAL value with a small Fortran format subset. */
const char *achar_s(int code); /* Build a one-character string from an integer code. */
int iachar_s(const char *s); /* Return the code of the first character, or zero for empty input. */
int getcwd_s(char *dst, int len); /* Fill a CHARACTER buffer with the current working directory. */
void pause_s(const char *msg); /* Implement legacy PAUSE by printing an optional message and waiting for Enter. */
void set_command_args_s(int argc, char **argv); /* Record the process command line for get_command_argument/command_argument_count. */
int get_command_length_s(void); /* Return the length of the full command line used by GET_COMMAND. */
void get_command_s(char *dst, int len); /* Copy the full command line into a CHARACTER buffer. */
int command_argument_count_s(void); /* Return the number of command arguments excluding argv[0]. */
void get_command_argument_s(int idx, char *dst, int len); /* Copy argv[idx] into a CHARACTER buffer or blank-fill if unavailable. */
void get_command_argument_full_s(int idx, char *dst, int len, int *len_out, int *status_out); /* Copy argv[idx] and report effective length/status for GET_COMMAND_ARGUMENT. */
void get_environment_variable_s(const char *name, char *dst, int len); /* Copy an environment variable value into a CHARACTER buffer or blank-fill if unavailable. */
void get_environment_variable_full_s(const char *name, char *dst, int len, int *len_out, int *status_out); /* Copy an environment variable value and report effective length/status. */
const char *compiler_version_s(void); /* Return a short xf2c/compiler description string. */
const char *compiler_options_s(void); /* Return a short compiler-options description string. */
void date_and_time_s(char *date, int date_len, char *time_s, int time_len, char *zone, int zone_len, int *values, int nvalues); /* Fill DATE_AND_TIME outputs for any present arguments. */
double cpu_time_s(void); /* Return process CPU time in seconds. */
int64_t system_clock_count_s(void); /* Return the current SYSTEM_CLOCK count using a monotonic millisecond clock. */
int64_t system_clock_count_rate_s(void); /* Return the SYSTEM_CLOCK tick rate. */
int64_t system_clock_count_max_s(void); /* Return the SYSTEM_CLOCK wraparound maximum. */
int bit_size_int_s(int x); /* Return the number of bits in the default INTEGER representation. */
long long bit_size_ll_s(long long x); /* Return the number of bits in the INTEGER(KIND=8) representation. */
int btest_int_s(int x, int pos); /* Test one bit of a default INTEGER value. */
int btest_ll_s(long long x, int pos); /* Test one bit of an INTEGER(KIND=8) value. */
int ibits_int_s(int x, int pos, int len); /* Extract a bit field from a default INTEGER value. */
long long ibits_ll_s(long long x, int pos, int len); /* Extract a bit field from an INTEGER(KIND=8) value. */
int ibset_int_s(int x, int pos); /* Set one bit in a default INTEGER value. */
long long ibset_ll_s(long long x, int pos); /* Set one bit in an INTEGER(KIND=8) value. */
int ibclr_int_s(int x, int pos); /* Clear one bit in a default INTEGER value. */
long long ibclr_ll_s(long long x, int pos); /* Clear one bit in an INTEGER(KIND=8) value. */
int ishft_int_s(int x, int shift); /* Logical bit shift on a default INTEGER value. */
long long ishft_ll_s(long long x, int shift); /* Logical bit shift on an INTEGER(KIND=8) value. */
int ishftc_int_s(int x, int shift, int size); /* Circular bit shift on a default INTEGER value. */
long long ishftc_ll_s(long long x, int shift, int size); /* Circular bit shift on an INTEGER(KIND=8) value. */
void mvbits_int_s(int from, int frompos, int len, int *to, int topos); /* Copy a bit field between default INTEGER values. */
void mvbits_ll_s(long long from, int frompos, int len, long long *to, int topos); /* Copy a bit field between INTEGER(KIND=8) values. */
int popcnt_int_s(int x); /* Count set bits in a default INTEGER value. */
int popcnt_ll_s(long long x); /* Count set bits in an INTEGER(KIND=8) value. */
int poppar_int_s(int x); /* Return the parity of set bits in a default INTEGER value. */
int poppar_ll_s(long long x); /* Return the parity of set bits in an INTEGER(KIND=8) value. */
int leadz_int_s(int x); /* Count leading zero bits in a default INTEGER value. */
int leadz_ll_s(long long x); /* Count leading zero bits in an INTEGER(KIND=8) value. */
int trailz_int_s(int x); /* Count trailing zero bits in a default INTEGER value. */
int trailz_ll_s(long long x); /* Count trailing zero bits in an INTEGER(KIND=8) value. */

int open_unit(int unit, const char *file, const char *action, const char *status); /* Open a file and bind it to a simple logical-unit table entry. */
int close_unit(int unit); /* Close the file currently associated with a logical unit number. */
int xf2c_close_unit(int unit); /* Collision-safe alias for close_unit() used when generated identifiers shadow the runtime name. */
int inquire_file_info(const char *file, int *exist_out, int *opened_out, char *name_out, int name_len); /* Inquire by file name for existence, opened status, and canonical name. */
int inquire_unit_info(int unit, int *opened_out, char *name_out, int name_len, char *access_out, int access_len, char *form_out, int form_len, char *action_out, int action_len); /* Inquire by logical unit for opened status and simple access/form/action metadata. */
void write_fmt_real_str_s(char *dst, int dst_len, const char *fmt, double value); /* Internal WRITE of one real under a run-time format such as (f0.6) or (es22.5e4). */
void write_fmt_int_str_s(char *dst, int dst_len, const char *fmt, long long value); /* Internal WRITE of one integer under a run-time format such as (i5) or (i0). */
void print_list_directed_real64(const char *prefix, double x, int newline, int general); /* Print a real scalar using Fortran-like NaN/Inf spellings. */
int rewind_unit(int unit); /* Reposition an open logical unit to the beginning of the file. */
int backspace_unit(int unit); /* Reposition an open logical unit to the start of the previous record. */
int alloc_unit(void); /* Pick the first unused logical unit number in a simple fixed table. */
int write_bytes_unit(int unit, long pos1, const void *buf, size_t elem_size, int count); /* Write raw stream bytes at the current position or a 1-based stream POS. */
int read_bytes_unit(int unit, long pos1, void *buf, size_t elem_size, int count); /* Read raw stream bytes at the current position or a 1-based stream POS. */
void write_a(int unit, const char *s); /* Write one character record with a trailing newline. */
void write_i0_then_words(int unit, int iv, int n, const char *const *words); /* Write i0 followed by n space-separated character items. */
int write_words_unit(int unit, int n, const char *const *words); /* Write n space-separated character items to an external unit. */
int write_int_float_record(int unit, int iw, int fw, int fd, int iv, double rv); /* Write one formatted INTEGER/REAL text record. */
int write_first_int_unit(int unit, int v); /* Write one list-directed INTEGER item to an external unit. */
int write_first_float_unit(int unit, float v); /* Write one list-directed REAL item to an external unit. */
int write_first_double_unit(int unit, double v); /* Write one list-directed DOUBLE PRECISION item to an external unit. */
int read_a(int unit, char *buf, int len); /* Read one character record and blank-pad the destination buffer. */
int read_a_stdin(char *buf, int len); /* Read one character record from standard input and blank-pad the destination buffer. */
int skip_record_unit(int unit); /* Read and discard one text record from an external unit. */
int read_int_float_record(int unit, int *iv, float *rv); /* Read one whitespace-separated INTEGER/REAL text record. */
int read_int_double_record(int unit, int *iv, double *rv); /* Read one whitespace-separated INTEGER/DOUBLE text record. */
int read_first_int_unit(int unit, int *out); /* Read the leading INTEGER item from an external list-directed record. */
int read_first_float_unit(int unit, float *out); /* Read the leading REAL item from an external list-directed record. */
int read_first_double_unit(int unit, double *out); /* Read the leading DOUBLE PRECISION item from an external list-directed record. */
int read_first_word_alloc_unit(int unit, char **out); /* Read the leading whitespace-delimited word from an external list-directed record into a heap string. */
int count_eq_char_scalar_1d(int n, char *const *arr, const char *scalar); /* Count arr(i) == scalar over a rank-1 character array. */
int count_ne_char_scalar_1d(int n, char *const *arr, const char *scalar); /* Count arr(i) /= scalar over a rank-1 character array. */
int any_eq_char_scalar_1d(int n, char *const *arr, const char *scalar); /* Return true if any arr(i) == scalar for a rank-1 character array. */
int any_ne_char_scalar_1d(int n, char *const *arr, const char *scalar); /* Return true if any arr(i) /= scalar for a rank-1 character array. */
int all_eq_char_scalar_1d(int n, char *const *arr, const char *scalar); /* Return true if all arr(i) == scalar for a rank-1 character array. */
int all_ne_char_scalar_1d(int n, char *const *arr, const char *scalar); /* Return true if all arr(i) /= scalar for a rank-1 character array. */
int read_ints_unit(int unit, int n, int *out); /* Read one external list-directed record containing n INTEGER items. */
int read_floats_unit(int unit, int n, float *out); /* Read one external list-directed record containing n REAL items. */
int read_doubles_unit(int unit, int n, double *out); /* Read one external list-directed record containing n DOUBLE PRECISION items. */
int read_words_unit(int unit, int nw, char **words); /* Read one external list-directed record as nw whitespace-delimited words. */
int read_words_after_int_unit(int unit, int nw, char **words); /* Read one external list-directed record containing an initial count followed by nw words. */
int read_int_s(const char *s, int *out); /* Parse a scalar INTEGER from an internal character buffer. */
int read_float_s(const char *s, float *out); /* Parse a scalar REAL from an internal character buffer. */
int read_double_s(const char *s, double *out); /* Parse a scalar DOUBLE PRECISION value from an internal character buffer. */
int read_first_int_s(const char *s, int *out); /* Parse the leading INTEGER item from an internal list-directed record. */
int read_first_float_s(const char *s, float *out); /* Parse the leading REAL item from an internal list-directed record. */
int read_first_double_s(const char *s, double *out); /* Parse the leading DOUBLE PRECISION item from an internal list-directed record. */
int read_first_word_s(const char *s, char *out, int len); /* Parse the leading whitespace-delimited word from an internal list-directed record. */
int read_first_word_alloc_s(const char *s, char **out); /* Parse the leading whitespace-delimited word from an internal list-directed record into a heap string. */
int read_words_after_int_s(const char *s, int nw, char **words); /* Parse an initial count followed by whitespace-delimited words. */
int count_fields(const char *line); /* Count comma-separated fields in a trimmed input line. */
void split_csv_line(const char *line, int n, char **fields); /* Split a trimmed CSV line on commas into a fixed output field array. */
void fill_rand_1d_float(int n, float *x); /* Fill a 1D REAL array with uniform pseudo-random values in [0, 1]. */
void fill_rand_1d_double(int n, double *x); /* Fill a 1D DOUBLE PRECISION array with uniform pseudo-random values in [0, 1]. */
void rng_seed(int64_t seed); /* Seed the shared MT19937-64 generator with one integer seed. */
void rng_seed_vector(int n, const int64_t *seed); /* Seed the shared MT19937-64 generator from an integer seed vector. */
double runif(void); /* Return one reproducible uniform variate in [0, 1). */
double *runif_1d(int n); /* Allocate and return a 1D DOUBLE PRECISION array of reproducible MT19937-64 uniforms. */
void fill_runif_1d(int n, double *x); /* Fill a 1D DOUBLE PRECISION array with reproducible MT19937-64 uniforms. */
void fill_runif_2d(int n1, int n2, double *x); /* Fill a 2D DOUBLE PRECISION array with reproducible MT19937-64 uniforms. */

float sum_1d_float(int n, const float *x); /* Sum all elements of a 1D REAL array. */
double sum_1d_double(int n, const double *x); /* Sum all elements of a 1D DOUBLE PRECISION array. */
int sum_1d_int(int n, const int *x); /* Sum all elements of a 1D INTEGER array. */
float product_1d_float(int n, const float *x); /* Multiply all elements of a 1D REAL array. */
double product_1d_double(int n, const double *x); /* Multiply all elements of a 1D DOUBLE PRECISION array. */
int product_1d_int(int n, const int *x); /* Multiply all elements of a 1D INTEGER array. */
float minval_1d_float(int n, const float *x); /* Return the smallest element of a 1D REAL array. */
double minval_1d_double(int n, const double *x); /* Return the smallest element of a 1D DOUBLE PRECISION array. */
int minval_1d_int(int n, const int *x); /* Return the smallest element of a 1D INTEGER array. */
float maxval_1d_float(int n, const float *x); /* Return the largest element of a 1D REAL array. */
double maxval_1d_double(int n, const double *x); /* Return the largest element of a 1D DOUBLE PRECISION array. */
int maxval_1d_int(int n, const int *x); /* Return the largest element of a 1D INTEGER array. */
int count_1d_int(int n, const int *x); /* Count nonzero elements of a 1D LOGICAL/INTEGER mask array. */
int any_1d_int(int n, const int *x); /* Return whether any element of a 1D LOGICAL/INTEGER mask is true. */
int all_1d_int(int n, const int *x); /* Return whether every element of a 1D LOGICAL/INTEGER mask is true. */
int any_eq_1d_int(int n, int u, const int *v); /* Return whether any 1D INTEGER/LOGICAL element equals a scalar. */
int any_eq_1d_float(int n, float u, const float *v); /* Return whether any 1D REAL element equals a scalar. */
int any_eq_1d_double(int n, double u, const double *v); /* Return whether any 1D DOUBLE PRECISION element equals a scalar. */
int any_eq_1d_string(int n, const char *u, char *const *v); /* Return whether any 1D CHARACTER element equals a scalar, ignoring trailing blanks. */
int any_eq_1d_charbuf(int n, int elem_len, const char *u, const char *v); /* Return whether any fixed-length CHARACTER buffer element equals a scalar, ignoring trailing blanks. */
float dot_product_1d_float(int n, const float *x, const float *y); /* Compute the dot product of two 1D REAL arrays. */
double dot_product_1d_double(int n, const double *x, const double *y); /* Compute the dot product of two 1D DOUBLE PRECISION arrays. */
int dot_product_1d_int(int n, const int *x, const int *y); /* Compute the dot product of two 1D INTEGER arrays. */

#endif
