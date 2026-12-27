module xarray_func_div_scalar_mod
implicit none
contains

function sd(xx,xmean) result(xsd)
real, intent(in) :: xx(:)
real, intent(in), optional :: xmean
real :: xsd
xsd = sqrt(sum(xx * xx))
end function sd

function stat_vec_str(xx) result(xstat)
real, intent(in) :: xx(:)
real :: xstat
xstat = sd(xx) / sqrt(1.0 * max(1, size(xx)))
end function stat_vec_str

end module xarray_func_div_scalar_mod

program xarray_func_div_scalar
use xarray_func_div_scalar_mod
implicit none
print *, stat_vec_str([3.0, 4.0])
end program xarray_func_div_scalar
