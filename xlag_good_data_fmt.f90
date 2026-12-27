program xlag_good_data_fmt
implicit none
integer, parameter :: dp = kind(1.0d0)
real(kind=dp) :: xvec(4), yvec(4)
logical :: xgood(4), ygood(4)
integer :: i

xvec = [10.0_dp, 20.0_dp, 30.0_dp, 40.0_dp]
xgood = .true.
call lag_good_data(-1, xvec, xgood, yvec, ygood, ydefault=-999.0_dp)
write (*,"(a)") "i xgood ygood xx yy"
do i = 1, 4
   write (*,"(i7,2l7,2f7.1)") i, xgood(i), ygood(i), xvec(i), yvec(i)
end do

contains

subroutine lag_good_data(nlag, xx, xgood, yy, ygood, ydefault)
integer, intent(in) :: nlag
real(kind=dp), intent(in) :: xx(:)
logical, intent(in) :: xgood(:)
real(kind=dp), intent(out) :: yy(:)
logical, intent(out) :: ygood(:)
real(kind=dp), intent(in), optional :: ydefault
integer :: i, j, nobs

nobs = size(xx)
do i = 1, nobs
   j = i + nlag
   if (j > 0 .and. j <= nobs) then
      yy(i) = xx(j)
      ygood(i) = xgood(j)
   else
      ygood(i) = .false.
   end if
end do
if (present(ydefault)) then
   where (.not. ygood) yy = ydefault
end if
end subroutine lag_good_data

end program xlag_good_data_fmt
