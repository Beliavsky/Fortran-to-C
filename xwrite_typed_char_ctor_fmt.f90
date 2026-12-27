program xwrite_typed_char_ctor_fmt
implicit none
character(len=*), parameter :: fmt_a = "(100a10)"

write (*,fmt_a) [character(len=100)::"one","two","three","four","five","six","seven","eight","nine","ten"]
end program xwrite_typed_char_ctor_fmt
