import EinsteinFull.Dec19.Statements
import EinsteinFull.Frozen.SharpExample

/-!
# A law with a nonzero linear error term

The statement is the one already proved.
-/

namespace EinsteinFull.Dec19

/-- In every dimension there is a law whose first error in the mobility is linear in the force. -/
theorem sharpExample_proved : SharpExampleStatement :=
  fun d hd => Frozen.sharp_example d hd

#print axioms sharpExample_proved

end EinsteinFull.Dec19
