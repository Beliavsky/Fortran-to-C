program xstr_int_literal_substring
implicit none

print *, trim(str_int(507))
print *, trim(str_int(-42, 5, "id="))

contains

function str_int(i, ndigits, prefix) result(ch)
integer, intent(in) :: i
integer, intent(in), optional :: ndigits
character(len=*), intent(in), optional :: prefix
character(len=20) :: ch
integer :: temp, digit, nlen, nzeros

ch = ""
temp = abs(i)
do
   digit = mod(temp, 10) + 1
   ch = "0123456789"(digit:digit) // ch
   temp = temp/10
   if (temp == 0) exit
end do
if (present(ndigits)) then
   nlen = len_trim(ch)
   nzeros = ndigits - nlen
   if (nzeros > 0) ch = repeat("0", nzeros) // ch
end if
if (i < 0) ch = "-" // trim(ch)
if (present(prefix)) ch = trim(prefix) // trim(ch)
end function str_int

end program xstr_int_literal_substring
