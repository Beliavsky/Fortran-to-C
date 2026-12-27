module xjoin_fixed_write_trim_vec_mod
implicit none
contains

function join_fixed(words,nlen) result(text)
character (len=*), intent(in)    :: words(:)
integer          , intent(in)    :: nlen
character (len=size(words)*nlen) :: text
integer                          :: i
character (len=100)              :: fmt_t
write (fmt_t,"('(10000a',i0,')')") nlen
write (text,fmt_t) (trim(words(i)),i=1,size(words))
end function join_fixed

subroutine write_trim_vec(strings,prefix,suffix,outu)
character (len=*), intent(in)           :: strings(:)
character (len=*), intent(in), optional :: prefix,suffix
integer          , intent(in), optional :: outu
integer                                 :: outu_,i
character (len=10)                      :: prefix_,suffix_
prefix_ = "'"
suffix_ = "'"
if (present(prefix)) prefix_ = prefix
if (present(suffix)) suffix_ = suffix
outu_ = 6
if (present(outu)) outu_ = outu
write (outu_,"(100(a,1x))") (trim(prefix_) // trim(strings(i)) // trim(suffix_),i=1,size(strings))
end subroutine write_trim_vec

end module xjoin_fixed_write_trim_vec_mod

program xjoin_fixed_write_trim_vec
use xjoin_fixed_write_trim_vec_mod
implicit none
print*,join_fixed(["boy ","girl","a   ","tree"],10)
call write_trim_vec(["boy ","girl","a   ","tree"," b  "])
call write_trim_vec(["boy ","girl","a   ","tree"," b  "],prefix='"',suffix='"')
end program xjoin_fixed_write_trim_vec
