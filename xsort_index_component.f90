module sort_index_component_mod
implicit none

type :: date
   integer :: y, m, d
end type date

type :: dataframe_index_date
   type(date), allocatable :: index(:)
contains
   procedure :: sort_index
end type dataframe_index_date

contains

subroutine sort_index(self, perm)
class(dataframe_index_date), intent(in out) :: self
integer, intent(in) :: perm(:)

self%index = self%index(perm)

end subroutine sort_index

end module sort_index_component_mod

program main
use sort_index_component_mod
implicit none
type(dataframe_index_date) :: df
integer :: perm(3)

allocate(df%index(3))
df%index(1) = date(2020, 1, 3)
df%index(2) = date(2020, 1, 1)
df%index(3) = date(2020, 1, 2)
perm = [2, 3, 1]

call df%sort_index(perm)

print *, df%index(1)%y, df%index(1)%m, df%index(1)%d
print *, df%index(2)%y, df%index(2)%m, df%index(2)%d
print *, df%index(3)%y, df%index(3)%m, df%index(3)%d

end program main
