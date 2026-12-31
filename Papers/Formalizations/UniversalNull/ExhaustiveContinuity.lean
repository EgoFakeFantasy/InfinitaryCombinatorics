import Formalizations.UniversalNull.RandomOrder
import Formalizations.UniversalNull.ChargeSupremum
import Formalizations.UniversalNull.LawOrder

/-! An exhaustive charge is continuous on directed joins. Exhaust the lower closure, then compare each approximant with a member of the given family. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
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
variable (hw : M.IsOmega w) (py : pow P w)
open InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open Mesh
local_alias "val" => UnitReal_d pairs w
local_alias "bor" => Borel_d pairs w P
open RandomInput Samples.Disintegration
variable (rand : Full_d pairs w P D V) (reg : Forest.Regular_d M D V B S z)
    (alg : BooleanZF.Cba_d pairs B S z)
    (pg : Probability_d pairs w B S z g) (exh : Exhaustive_d pairs w B S z g)

include hw alg pg exh in
theoremₛ charge_continuous (sub : M.MemberSubset I B) (sup : BooleanZF.Bsup_d pairs B S I W)
    (dir : ∀ X, M.mem X I → ∀ Y, M.mem Y I → ∃ A, M.mem A I ∧ ent X A S ∧ ent Y A S)
    (wr : ent W r g) (ht : val t) (bound : ∀ X, M.mem X I → ∃ s, ent X s g ∧ ValueLE_d M s t) :
    ValueLE_d M r t := by
  have hr := (pg.2.1 _ _ wr).1
  by_cases eq : W = z
  · apply lower_zero Z hw hr ht
    rintro ⟨n,k,nk,i,ik⟩
    exact (pg.2.1 _ _ wr).2.1 eq n k nk i ik
  obtainₛ E,cut := ⟪v ∈ B | ∃ X ∈ I, entry_sat_l(v,X,S)⟫
  have eb : M.MemberSubset E B := fun _ h => ((cut _).mp h).1
  have ew : ∀ v, M.mem v E → ent v W S := by
    intro v ve
    obtain ⟨vb,X,xi,vx⟩ := (cut _).mp ve
    exact alg.order.trans _ _ _ vb (sub _ xi) sup.1 vx (sup.2.1 _ xi)
  have dense : ∀ p, M.mem p B → p ≠ z → ent p W S →
      ∃ x, M.mem x E ∧ x ≠ z ∧ ent x p S := by
    intro p pb pos pw
    obtain ⟨x,xb,nz,xp,u⟩ := sup_refinement Z alg sub sup pb pos pw
    exact ⟨x,(cut _).mpr ⟨xb,u⟩,nz,xp⟩
  have closed : ∀ x, M.mem x E → ∀ y, M.mem y E → BooleanZF.Meet_d pairs B S x y z →
      ∀ v, BooleanZF.Join_d pairs B S x y v → M.mem v E := by
    intro x xe y ye _ v add
    obtain ⟨xb,X,xi,a⟩ := (cut _).mp xe
    obtain ⟨yb,Y,yi,b⟩ := (cut _).mp ye
    obtain ⟨A,ai,c,d⟩ := dir _ xi _ yi
    exact (cut _).mpr ⟨add.1,A,ai,(add.2 _ (sub _ ai)).mpr
      ⟨alg.order.trans _ _ _ xb (sub _ xi) (sub _ ai) a c,
       alg.order.trans _ _ _ yb (sub _ yi) (sub _ ai) b d⟩⟩
  obtain ⟨_,_,fg⟩ := pg.1
  apply from_error hr ht ((1+1)+(1+1) : Mesh Z hw)
  intro n
  obtain ⟨x,xe,y,yb,dis,add,tiny⟩ := exh W sup.1 eq E eb ew dense closed _ n.mem
  obtain ⟨xb,X,xi,xx⟩ := (cut _).mp xe
  obtain ⟨s,xs,le⟩ := bound _ xi
  obtain ⟨u,_,xu⟩ := fg.2.2 _ xb
  obtain ⟨v,_,yv⟩ := fg.2.2 _ yb
  have hu := (pg.2.1 _ _ xu).1
  have hv := (pg.2.1 _ _ yv).1
  have hs := (pg.2.1 _ _ xs).1
  have m := (sum_error hu hv hr (pg.2.2 _ _ _ _ _ _ xu yv wr dis add) n).2
  have zero : digit hv n = 0 := Pricing.mesh_zero Z (tiny _ _ yv (digit_entry hv n))
  rw [zero,add_zero] at m
  rw [← add_assoc]
  exact le_trans m (add_le_add_left
    (le_trans ((value_le hu hs).mp (charge_le Z hw alg pg xu xs xx) n)
      (by rw [← add_assoc]; exact add_le_add_left ((value_le hs ht).mp le n) _)) _)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Laws
