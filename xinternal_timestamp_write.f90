program xinternal_timestamp_write
implicit none
character(len=19) :: str
integer :: ival(8)
ival = [2026, 5, 1, 0, 7, 8, 9, 0]
write (str,"(i4.4,2('-',i2.2),1x,i2.2,2(':',i2.2))") ival([1,2,3,5,6,7])
print *, "'" // trim(str) // "'"
end program xinternal_timestamp_write