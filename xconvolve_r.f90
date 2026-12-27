module r_mod
use, intrinsic :: iso_fortran_env, only: real64
implicit none
private
integer, parameter :: dp = real64

public :: numeric, runif_vec

contains

pure function numeric(n) result(out)
! Allocate a length-n real vector initialized to zero.
integer, intent(in) :: n
real(kind=dp), allocatable :: out(:)
allocate(out(max(0, n)))
if (n > 0) out = 0.0_dp
end function numeric

function runif_vec(n) result(x)
! Return a length-n vector of U(0,1) variates.
integer, intent(in) :: n
real(kind=dp), allocatable :: x(:)
allocate(x(n))
call random_number(x)
end function runif_vec

end module r_mod

! transpiled by xr2f.py from xconvolve.r on 2026-05-30 18:16:21
module convolve_mod
use, intrinsic :: iso_fortran_env, only: dp => real64
use r_mod, only: numeric
implicit none

contains

pure function slow_convolve(a, b) result(slow_convolve_result)
real(kind=dp), intent(in) :: a(:), b(:)
real(kind=dp), allocatable :: slow_convolve_result(:)
integer :: i, j
real(kind=dp), allocatable :: ab(:)
ab = numeric(size(a) + size(b) - 1)
do i = 1, size(a)
   do j = 1, size(b)
      ab(i + j - 1) = ab(i + j - 1) + a(i) * b(j)
   end do
end do
slow_convolve_result = ab
end function slow_convolve

end module convolve_mod

program xconvolve
use convolve_mod
use r_mod, only: runif_vec
implicit none

write(*,"(g0)") sum((slow_convolve(runif_vec(100000),runif_vec(100))))
end program xconvolve
