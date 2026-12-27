  program xseq_print
  implicit none
  print *, "seq(3)=", seq(3), " seq(1)=", seq(1), " seq(0)=", seq(0), " seq(-2)=", seq(-2)

  contains

  pure function seq(n) result(ii)
  integer, intent(in) :: n
  integer :: ii(max(0,n))
  integer :: i

  do i = 1, n
     ii(i) = i
  end do
  end function seq

end program xseq_print
