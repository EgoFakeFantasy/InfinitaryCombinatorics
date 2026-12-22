import Formalizations.UniversalNull.BandReal
import Formalizations.UniversalNull.TrialAccuracy

/-! A profile assigns a unit-interval value to each voter. Summing the
mesh digits means counting pairs below their graphs, using the actual
finite subsets of the model. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
open Birth
variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {a₀ a₁ c₀ c₁ j₀ j₁ t₀ t₁ f₀ f₁ D₀ D₁ d₀ d₁ X₀ X₁ Y₀ Y₁ u₀ u₁ r₀ r₁ : M.Domain}
open Mesh
namespace Average
variable {hw : M.IsOmega w} {k₀ k₁ m₀ m₁ n₀ n₁ p₀ p₁ b₀ b₁ e₀ e₁ x₀ x₁ y₀ y₁ v₀ v₁ g₀ g₁ : M.Domain}

section
variable (K₀ : kpair_convention_l.Interpretation M)
set_predicate Profile_d / profile_m (w J f) in M using K₀ :=
  ⟪∀ j ∈ J, ∃ r, entry_sat_l(j,r,f) ∧ unitReal_sat_l(w,r) ∧
    ∀ s, entry_sat_l(j,s,f) → Formula.satisfies_extensionalEq_iff_eq(s,r)⟫

set_predicate Strip_d / strip_m (D f n X) in M using K₀ :=
  ⟪∀ u, u ∈ X ↔ ∃ j ∈ D, ∃ r k, entry_sat_l(j,r,f) ∧
      entry_sat_l(n,k,r) ∧ ∃ i ∈ k, kpair_sat_l(u,j,i)⟫

set_predicate Total_d / total_m (D f n k) in M using K₀ :=
  ⟪∃ X, Strip_d(D,f,n,X) ∧ Formula.satisfies_isCardinalOf_iff(k,X)⟫
end

def atVoter (p : Profile_d pairs w J f) (m : M.mem j J) := (p j m).choose

theoremₛ voter_real (p : Profile_d pairs w J f) (m : M.mem j J) :
    UnitReal_d pairs w (atVoter Z p m) := (p j m).choose_spec.2.1

theoremₛ voter_entry (p : Profile_d pairs w J f) (m : M.mem j J) :
    ent j (atVoter Z p m) f := (p j m).choose_spec.1

def term (p : Profile_d pairs w J f) (n : Mesh Z hw) (m : M.mem j J) : Mesh Z hw :=
  digit (voter_real Z p m) n

theoremₛ term_le (p : Profile_d pairs w J f) (n : Mesh Z hw) (m : M.mem j J) :
    term Z p n m ≤ n := digit_le (voter_real Z p m) n

theoremₛ strip_read (p : Profile_d pairs w J f) (n : Mesh Z hw) (sub : M.MemberSubset D J)
    (strip : Strip_d (M := M) D f n.val X) (u : M.Domain) :
    M.mem u X ↔ ∃ j, ∃ h : M.mem j D, ∃ i, M.mem i (term Z p n (sub j h)).val ∧ KPair_d M u j i := by
  rw [strip u]
  constructor
  · rintro ⟨j,h,r,k,jr,nk,i,ik,key⟩
    have e : r = atVoter Z p (sub j h) := (p j (sub j h)).choose_spec.2.2 r jr
    subst r
    have eq := digit_at (voter_real Z p (sub j h)) (n := n) nk
    exact ⟨j,h,i,eq.symm ▸ ik,key⟩
  rintro ⟨j,h,i,ik,key⟩
  exact ⟨j,h,_,_,voter_entry Z p (sub j h),digit_entry (voter_real Z p (sub j h)) n,i,ik,key⟩

theoremₛ strip_exists (p : Profile_d pairs w J f) (n : Mesh Z hw) (sub : M.MemberSubset D J)
    (fd : fin D) : ∃ X, Strip_d (M := M) D f n.val X ∧ fin X := by
  let N := n.val
  obtainₛ B,pd := ⟪D × N⟫ using pairs
  obtainₛ X,cut := ⟪u ∈ B | ∃ j ∈ D, ∃ r k, entry_sat_l(j,r,f) ∧
    entry_sat_l(N,k,r) ∧ ∃ i ∈ k, kpair_sat_l(u,j,i)⟫
  refine ⟨X,?_,ZF.finite_subset_l pairs zf (ZF.finite_product_l pairs zf hw fd n.small pd)
    (fun u h => ((cut u).mp h).1)⟩
  intro u
  refine ⟨fun h => ((cut u).mp h).2,fun h => (cut u).mpr ⟨?_,h⟩⟩
  obtain ⟨j,hj,r,k,jr,nk,i,ik,key⟩ := h
  have eq : r = atVoter Z p (sub j hj) := (p j (sub j hj)).choose_spec.2.2 r jr
  subst r
  have e := digit_at (voter_real Z p (sub j hj)) (n := n) nk
  exact (pd u).mpr ⟨j,hj,i,part_le (term_le Z p n (sub j hj)) i (e.symm ▸ ik),key⟩

theoremₛ total_exists (p : Profile_d pairs w J f) (n : Mesh Z hw) (sub : M.MemberSubset D J)
    (fd : fin D) : ∃ k : Mesh Z hw, Total_d pairs D f n.val k.val := by
  obtain ⟨X,s,fx⟩ := strip_exists Z p n sub fd
  exact ⟨size Z hw fx,X,s,size_spec fx⟩

def total (p : Profile_d pairs w J f) (n : Mesh Z hw) (sub : M.MemberSubset D J)
    (fd : fin D) : Mesh Z hw := (total_exists Z p n sub fd).choose

theoremₛ total_spec (p : Profile_d pairs w J f) (n : Mesh Z hw) (sub : M.MemberSubset D J)
    (fd : fin D) : Total_d pairs D f n.val (total Z p n sub fd).val :=
  (total_exists Z p n sub fd).choose_spec

theoremₛ total_eq (p : Profile_d pairs w J f) (n : Mesh Z hw) (sub : M.MemberSubset D J)
    (fd : fin D) (t : Total_d pairs D f n.val k) : (total Z p n sub fd).val = k := by
  obtain ⟨X,a,hx⟩ := total_spec Z p n sub fd
  obtain ⟨Y,b,hy⟩ := t
  have e := Z.1.eq_of_same_members X Y fun x => (a x).trans (b x).symm
  subst Y
  exact hx.1.eq_of_equinumerous zf pairs hy.1 (hx.2.trans zf pairs (hy.2.symm zf pairs))

end Average
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
