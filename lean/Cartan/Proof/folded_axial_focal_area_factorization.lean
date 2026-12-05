import Cartan.Spec.folded_axial_focal_area_factorization
import Cartan.Lib.SignedFocalAreaIdentities
import Cartan.Lib.SignedFocalAreaRegularity
import Cartan.Lib.SignedFocalAreaParity

noncomputable section

namespace Cartan.Proof

open AxialFocalWeightedEuler SignedFocalAreaModel SignedFocalAreaRegularity

theorem folded_axial_focal_area_factorization : Cartan.Spec.folded_axial_focal_area_factorization := by
  intro moving dim dimension param tube rows caps sectionMap buffer site member
  obtain ⟨domain, domainOpen, contains, valid⟩ := good_domain tube caps buffer member
  have large : 1 < dim := by omega
  have positive : 0 < param := SignedFocalAreaRadial.parameter_pos large
  let order := dim - 1
  refine ⟨domain, domainOpen, contains, density moving rows param order, mass moving rows param order, ?_,
    SignedFocalAreaIdentities.factors large valid⟩
  have center (point : Plane) (inside : point ∈ domain) :=
    mass_pos_continuous positive order ((valid point inside).2 0 (by norm_num [width]))
  exact {
    smooth := fun point inside height small velocity => density_smooth positive order ((valid point inside).2 height small.le) velocity
    positive := fun point inside => (center point inside).1
    continuousMass := fun point inside => (center point inside).2.continuousWithinAt
    convex := fun point inside height small => density_convex positive order ((valid point inside).2 height small.le)
    axial := fun point _ face height _ angular => SignedFocalAreaParity.axial moving rows param order point face height angular
    focal := fun point inside face height small radial => SignedFocalAreaParity.focal param order face ((valid point inside).2 height small.le) radial }

end Cartan.Proof
