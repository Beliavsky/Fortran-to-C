module gfortran_random_wrappers
use iso_c_binding
implicit none
contains

subroutine gfortran_random_seed_default_i4() bind(c)
call random_seed()
end subroutine gfortran_random_seed_default_i4

subroutine gfortran_random_seed_size_i4(n) bind(c)
integer(c_int), intent(out) :: n
call random_seed(size=n)
end subroutine gfortran_random_seed_size_i4

subroutine gfortran_random_seed_put_i4(n, seed) bind(c)
integer(c_int), value :: n
integer(c_int), intent(in) :: seed(n)
call random_seed(put=seed)
end subroutine gfortran_random_seed_put_i4

subroutine gfortran_random_seed_get_i4(n, seed) bind(c)
integer(c_int), value :: n
integer(c_int), intent(out) :: seed(n)
call random_seed(get=seed)
end subroutine gfortran_random_seed_get_i4

end module gfortran_random_wrappers
