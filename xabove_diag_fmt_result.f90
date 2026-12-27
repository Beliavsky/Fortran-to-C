program xabove_diag_fmt_result
implicit none
integer, parameter :: dp = kind(1.0d0)
real(kind=dp) :: xsq(4,4)
integer :: i
character(len=*), parameter :: fmt_cr = "(1x,a20,':',100f8.4)"

xsq = reshape([ &
   0.9394_dp, 0.1278_dp, 0.1703_dp, 0.8035_dp, &
   0.8009_dp, 0.4514_dp, 0.5833_dp, 0.3001_dp, &
   0.0069_dp, 0.6787_dp, 0.1766_dp, 0.7337_dp, &
   0.2724_dp, 0.6353_dp, 0.3715_dp, 0.8750_dp], shape(xsq))

write (*,"(/,'xsq=')")
do i=1,4
   write (*,"(100f10.4)") xsq(i,:)
end do
write (*,fmt_cr) "above_diag(xsq)", above_diag(xsq)

contains

pure function above_diag(xx) result(yy)
real(kind=dp), intent(in) :: xx(:,:)
real(kind=dp) :: yy((size(xx,1)*size(xx,1)-size(xx,1))/2)
integer :: i, j, iy, n1, n2

n1 = size(xx,1)
n2 = size(xx,2)
iy = 0
do i=1,n1
   do j=i+1,n2
      iy = iy + 1
      yy(iy) = xx(i,j)
      if (iy == size(yy)) return
   end do
end do
end function above_diag

end program xabove_diag_fmt_result
