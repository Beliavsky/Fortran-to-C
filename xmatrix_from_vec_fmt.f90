module xmatrix_from_vec_fmt_mod
implicit none
integer, parameter :: dp = kind(1.0d0)
interface matrix
   module procedure matrix_from_vec
end interface
contains
function matrix_from_vec(xvec) result(xmat)
real(kind=dp), intent(in) :: xvec(:)
real(kind=dp)             :: xmat(size(xvec),1)
xmat(:,1) = xvec
end function matrix_from_vec
end module xmatrix_from_vec_fmt_mod

program xmatrix_from_vec_fmt
use xmatrix_from_vec_fmt_mod, only: dp, matrix
implicit none
character(len=*), parameter :: fmt_cr = "(1x,a20,':',100f8.4)"
real(kind=dp) :: xvec(4), xmat(4,1)
xvec = [1.0_dp, 2.0_dp, 3.0_dp, 4.0_dp]
xmat = matrix(xvec)
write (*,fmt_cr) "xvec", xvec
write (*,fmt_cr) "xmat", xmat
end program xmatrix_from_vec_fmt