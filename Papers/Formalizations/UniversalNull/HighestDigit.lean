import Formalizations.UniversalNull.BandReal
import Formalizations.UniversalNull.Charge

/-! Coordinatewise maxima of digits give a single upper test real. The maximizing event may depend on the mesh. -/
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
open Samples Samples.Mesh Birth BooleanZF
variable {α₀ β₀ γ₀ β₁ α₁ τ₀ τ₁ χ φ Ω : M.Domain}

theoremₛ highest_digit (hw : M.IsOmega w) (ch : Charge_d pairs w A E o f) (sub : M.MemberSubset I A)
    (inh : ∃ x, M.mem x I) :
    ∃ t, UnitReal_d pairs w t ∧ (∀ x, M.mem x I → ∃ r, ent x r f ∧ ValueLE_d M r t) ∧
      ∀ n k, ent n k t → ∃ x, M.mem x I ∧ ∃ r, ent x r f ∧ ent n k r := by
  obtain_dep ⟨_,_,ff⟩ := ch.1
  obtainₛ t,ft,read := ⟪n ∈ w ↦ k ∈ w | k ∈ w ∧
    (∃ x ∈ I, ∃ r, entry_sat_l(x,r,f) ∧ entry_sat_l(n,k,r)) ∧
    ∀ y ∈ I, ∀ s l, entry_sat_l(y,s,f) → entry_sat_l(n,l,s) → l ∈ k ∨ l = k⟫ using pairs
  case total =>
    intro N hn
    let n : Mesh Z hw := ⟨N,hn⟩
    let S := (n+1).val
    have small x r k (xr : ent x r f) (nk : ent N k r) : M.mem k S := by
      have hr := (ch.2.1 _ _ xr).1
      rw [← digit_at (n := n) hr nk]
      exact (Mesh.lt_iff _ _).mp (lt_of_le_of_lt (digit_le hr n) (grows n Mesh.one_pos))
    obtainₛ B,cut := ⟪k ∈ S | ∃ x ∈ I, ∃ r, entry_sat_l(x,r,f) ∧ entry_sat_l(N,k,r)⟫
    have bs : M.MemberSubset B S := fun _ h => ((cut _).mp h).1
    obtain ⟨a,ha⟩ := inh
    obtain ⟨r,_,ar⟩ := ff.2.2 _ (sub _ ha)
    have nk := digit_entry (ch.2.1 _ _ ar).1 n
    obtain ⟨k,hk,high⟩ := ZF.finite_max_l pairs zf hw (n+1).cardinal.1
      (ZF.finite_subset_l pairs zf (n+1).small bs) bs
      ⟨_,(cut _).mpr ⟨small _ _ _ ar nk,a,ha,r,ar,nk⟩⟩
    exact ⟨k,(hw.isOrdinal kp).transitive S (n+1).mem k (bs _ hk),((cut _).mp hk).2,
      fun y hy s l ys nl => high l ((cut _).mpr ⟨small _ _ _ ys nl,y,hy,s,ys,nl⟩)⟩
  case unique =>
    rintro n _ k l ⟨hk,⟨x,hx,r,xr,nk⟩,maxk⟩ ⟨hl,⟨y,hy,s,ys,nl⟩,maxl⟩
    let a : Mesh Z hw := ⟨k,hk⟩
    let b : Mesh Z hw := ⟨l,hl⟩
    exact congrArg Mesh.val (le_antisymm ((bound_index b a).mp (maxl x hx r k xr nk))
      ((bound_index a b).mp (maxk y hy s l ys nl)))
  have atMax n k (nk : ent n k t) := ((read _ _).mp nk).2.2
  have high x (hx : M.mem x I) r (xr : ent x r f) (m l : Mesh Z hw) (ml : ent m.val l.val t) :
      digit (ch.2.1 _ _ xr).1 m ≤ l :=
    (bound_index _ _).mp ((atMax _ _ ml).2 x hx r _ xr (digit_entry _ m))
  have ht : UnitReal_d pairs w t := by
    apply real_of_bounds Z hw ft
    · intro n k nk
      obtain ⟨x,_,r,xr,nr⟩ := (atMax _ _ nk).1
      have hr := (ch.2.1 _ _ xr).1
      exact (Mesh.ext (digit_at (n := n) hr nr) : digit hr n = k) ▸ digit_le hr n
    intro n k m l nk ml
    obtain ⟨x,hx,r,xr,nr⟩ := (atMax _ _ nk).1
    have hr := (ch.2.1 _ _ xr).1
    rw [← (Mesh.ext (digit_at (n := n) hr nr) : digit hr n = k)]
    exact le_trans (coherent hr n m)
      (mul_le_mul_of_nonneg_right (add_le_add_left (high x hx r xr m l ml) _) n.nonneg)
  refine ⟨t,ht,?_,fun _ _ h => (atMax _ _ h).1⟩
  intro x hx
  obtain ⟨r,_,xr⟩ := ff.2.2 _ (sub _ hx)
  exact ⟨r,xr,from_error (ch.2.1 _ _ xr).1 ht (0 : Mesh Z hw)
    (fun n => by rw [add_zero]; exact high x hx r xr n _ (digit_entry ht n))⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
