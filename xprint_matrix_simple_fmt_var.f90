module xprint_matrix_simple_fmt_var_mod
implicit none
contains

subroutine print_matrix_simple(xx,fmt_r,outu)
real, intent(in) :: xx(:,:)
character(len=*), intent(in), optional :: fmt_r
integer, intent(in), optional :: outu
character(len=100) :: fmt_r_
integer :: i, outu_
fmt_r_ = "(1000(f10.4,1x))"
if (present(fmt_r)) fmt_r_ = fmt_r
outu_ = 6
if (present(outu)) outu_ = outu
do i=1,size(xx,1)
   write (outu_,fmt_r_) xx(i,:)
end do
end subroutine print_matrix_simple

end module xprint_matrix_simple_fmt_var_mod

program xprint_matrix_simple_fmt_var
use xprint_matrix_simple_fmt_var_mod
implicit none
real :: x(2,3)
x = reshape([1.0,2.0,3.0,4.0,5.0,6.0],[2,3])
call print_matrix_simple(x)
end program xprint_matrix_simple_fmt_var
