program xsize_array_func_result_arg
implicit none
integer, parameter :: dp = kind(1.0d0)

call print_shape(add_constant_columns(random_matrix(2, 3), [5.0_dp, 6.0_dp]))

contains

function add_constant_columns(xmat, xconst) result(ymat)
real(kind=dp), intent(in) :: xmat(:,:)
real(kind=dp), intent(in) :: xconst(:)
real(kind=dp) :: ymat(size(xmat, 1), size(xmat, 2) + size(xconst))

ymat = 0.0_dp
end function add_constant_columns

function random_matrix(nrow, ncol) result(xmat)
integer, intent(in) :: nrow
integer, intent(in) :: ncol
real(kind=dp) :: xmat(nrow, ncol)

xmat = 1.0_dp
end function random_matrix

subroutine print_shape(xx)
real(kind=dp), intent(in) :: xx(:,:)

print *, size(xx, 1), size(xx, 2)
end subroutine print_shape

end program xsize_array_func_result_arg
