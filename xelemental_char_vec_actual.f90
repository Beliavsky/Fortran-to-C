module xelemental_char_vec_actual_mod
implicit none
contains

elemental function istat_str(str) result(istat)
character(len=*), intent(in) :: str
integer :: istat
if (trim(str) == "mean") then
   istat = 1
else
   istat = 2
end if
end function istat_str

function stat_categories_many(istat,ncat,ix,xx) result(yy)
integer, intent(in) :: istat(:), ncat, ix(:)
real, intent(in) :: xx(:)
real :: yy(size(istat),ncat)
integer :: i
do i=1,size(istat)
   yy(i,:) = real(istat(i)) + sum(xx) + real(sum(ix))
end do
end function stat_categories_many

function stat_categories_many_str(cstat,ncat,ix,xx) result(yy)
character(len=*), intent(in) :: cstat(:)
integer, intent(in) :: ncat, ix(:)
real, intent(in) :: xx(:)
real :: yy(size(cstat),ncat)
yy = stat_categories_many(istat_str(cstat),ncat,ix,xx)
end function stat_categories_many_str

end module xelemental_char_vec_actual_mod

program xelemental_char_vec_actual
use xelemental_char_vec_actual_mod
implicit none
real :: yy(2,2)
yy = stat_categories_many_str(["mean","sd  "],2,[1,2],[10.0,20.0])
print *, yy
end program xelemental_char_vec_actual
