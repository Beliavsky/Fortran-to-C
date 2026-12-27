program xlogical_array_list_directed
implicit none
logical :: tf(4)
tf = [.true., .true., .false., .true.]
print *, tf, frac_true(tf)
tf = .true.
print *, tf, frac_true(tf)
tf = .false.
print *, tf, frac_true(tf)
contains
real function frac_true(xx) result(yy)
logical, intent(in) :: xx(:)
yy = count(xx) / real(max(1, size(xx)))
end function frac_true
end program xlogical_array_list_directed