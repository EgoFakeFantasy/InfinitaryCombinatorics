import Formalizations.UniversalNull.PrincipalLabelMap
import Formalizations.UniversalNull.TwinCoordinates

noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P Q f g h x y u v a b i j m n r s t X Y A B V T : M.Domain}
variable {R D k l p q c d A₀ N O C E F G H I J K L S U W z o : M.Domain}
variable {X₀ X₁ Y₀ Y₁ E₀ E₁ W₀ W₁ V₀ V₁ T₀ T₁ u₀ u₁ a₀ a₁ b₀ b₁ c₀ c₁ n₀ n₁ : M.Domain}
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
local_alias "fn" => M.IsSetFunctionFromTo pairs
open YesMetaZFC.SetTheory.Internal
variable {μ ν ξ η α β γ δ ρ σ τ E₂ X₂ Y₂ K₀ K₁ K₂ A₁ A₂ : M.Domain}
variable {e e₀ e₁ d₀ d₁ t₀ t₁ s₀ s₁ p₀ p₁ q₀ q₁ r₀ r₁ : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w)
open Insertion Forest
variable {Φ Ψ Λ : M.Domain} (oc : Cond_order_d M C K C)
variable (coding : OpensOn_d M C K u R Φ) (fw : fn W C u)
    (read : ∀ x a, ent x a W ↔ M.mem x C ∧ ∃ X, ent a X Φ ∧ Rpr_d C K C x X)

/- The image of the old value z in the new completion is precisely
the cylinder of the coordinate bound y. The two labels differ on a copy. -/
variable (M : Structure.{u}) in
set_predicate CoordinateValue_d / coordinateValue_m (R Φ P y z) in M :=
  ⟪∃ b Y, entry_sat_l(b,Y,Φ) ∧
    (∀ a X, entry_sat_l(a,X,Φ) → (entry_sat_l(a,z,R) ↔ entry_sat_l(a,b,R))) ∧
    ∀ x p, entry_sat_l(x,p,P) → (x ∈ Y ↔ entry_sat_l(p,y,R))⟫

include coding read in
theoremₛ coordinate_test (xa : ent x a W) (xp : ent x p P)
    (val : CoordinateValue_d M R Φ P y z) : ent a z R ↔ ent p y R := by
  obtain_dep ⟨b,Y,by',law,cut⟩ := val
  obtain_dep ⟨_,X,ax,_⟩ := (read _ _).mp xa
  exact (law _ _ ax).trans ((below_label coding read xa by').trans (cut _ _ xp))

include coding fw read in
theoremₛ coordinate_order (ha : M.mem a u) (val : CoordinateValue_d M R Φ P y z)
    (test : ∀ x b, ent x b W → ent b a R → ent b z R) : ent a z R := by
  obtain_dep ⟨c,Y,cy,law,_⟩ := val
  obtain_dep ⟨X,ax⟩ := coding.1 a ha
  apply (law _ _ ax).mpr
  apply (coding.2.2.2.2 _ _ _ _ ax cy).mpr
  intro x hx
  obtain_dep ⟨b,_,xb⟩ := fw.2.2 x ((coding.2.1 _ _ ax).2.1.1 _ hx).1
  obtain_dep ⟨_,U,bu,_⟩ := (read _ _).mp xb
  exact (below_label coding read xb cy).mp ((law _ _ bu).mp
    (test _ _ xb ((below_label coding read xb ax).mpr hx)))

include Z oc coding in
theoremₛ present_twins
    (left : ∀ y, M.mem y s → CoordinateValue_d M R Φ P y y)
    (right : ∀ y z, ent y z F → M.mem z t → CoordinateValue_d M R Φ Q y z)
    (base : ∀ y, M.mem y v → CoordinateValue_d M R Φ N y y) :
    ∃ W, PresentsTwins_d pairs s t u v R F C K P Q N W := by
  obtain_dep ⟨W,fw,law⟩ := principal_labels Z oc coding
  have reg := principal_regular Z oc coding fw law (fun _ h => proper Z h)
  exact ⟨W,fw,reg.mono,
    fun _ ha _ hb => coordinate_order Z coding fw law ha (base _ hb),
    fun _ _ xa => ⟨fun _ xp y hy => coordinate_test coding law xa xp (left y hy),
      fun _ xq y z yz hz => coordinate_test coding law xa xq (right y z yz hz),
      fun _ xr y hy => coordinate_test coding law xa xr (base y hy)⟩⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
