module xwrite_words_mod
implicit none
integer, parameter :: istdout = 6
contains
integer function default_integer(x, y) result(z)
integer, intent(in) :: x
integer, intent(in), optional :: y
if (present(y)) then
   z = y
else
   z = x
end if
end function default_integer

subroutine write_words(label, words, fmt_c, outu)
character(len=*), intent(in) :: label, words(:)
character(len=*), intent(in) :: fmt_c
integer, intent(in), optional :: outu
integer :: i, outu_, nw
outu_ = default_integer(istdout, outu)
nw = size(words)
write (outu_, fmt_c) trim(label), (trim(words(i)), i=1,nw)
end subroutine write_words
end module xwrite_words_mod

program xwrite_words
use xwrite_words_mod, only: write_words
implicit none
character(len=4) :: words(5)
words = [character(len=4) :: "adj", "noun", "verb", "adj", "noun"]
call write_words("words:", words, "(1000(1x,a))")
end program xwrite_words