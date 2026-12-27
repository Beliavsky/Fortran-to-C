program xends_with_char_vec
implicit none

print *, ends_with(["foo.bin ", "foo.txt ", "foo.bins", ".bin.abc"], ".bin")

contains

elemental function ends_with(text, string) result(tf)
character(len=*), intent(in) :: text
character(len=*), intent(in) :: string
logical :: tf
integer :: ntext
integer :: nstring

ntext = len_trim(text)
nstring = len_trim(string)
tf = ntext >= nstring .and. text(ntext-nstring+1:ntext) == string(:nstring)
end function ends_with

end program xends_with_char_vec
