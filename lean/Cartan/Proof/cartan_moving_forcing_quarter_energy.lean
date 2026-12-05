import Cartan.Spec.cartan_moving_forcing_quarter_energy
import Cartan.Lib.MovingQuarterIntegratedTransfer
import Cartan.Lib.MovingRegularCofactorFields

namespace Cartan.Proof

theorem cartan_moving_forcing_quarter_energy : Cartan.Spec.cartan_moving_forcing_quarter_energy := by
  intro moving _ _ nodes _ envelope _ closed param member
  obtain ⟨regular, continuous⟩ := MovingRegularCofactorFields.fields_regular moving closed
  apply MovingQuarterIntegratedTransfer.energy_of_regular moving nodes envelope member regular
  apply continuous param
  intro pos hp
  exact ((envelope param member).1 param member pos.1 pos.2 ⟨hp.1.1, hp.2⟩).1

end Cartan.Proof
