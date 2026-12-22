import Formalizations.UniversalNull.TrialAccuracy
import Formalizations.UniversalNull.TrialRescale
import Formalizations.UniversalNull.ValuePositive

/-! Multiplication of closed-grid unit values via an internal error
bound. At precision p the error in the product of the digits is O(p),
including at nonstandard precisions. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} {Z : M.Models ZFC}
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}

variable {C O N v u o : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "fin" => Finite_d pairs w
local_alias "prod" => M.IsCartesianProduct pairs
variable {hw : M.IsOmega w}

open Mesh

variable (K₀ : kpair_convention_l.Interpretation M) in
set_predicate ProductValue_d / productValue_m (w r s t) in M using K₀ :=
  ⟪∃ c ∈ w, ∀ p ∈ w, ∀ k i j, entry_sat_l(p,k,r) → entry_sat_l(p,i,s) → entry_sat_l(p,j,t) →
    ∃ X Y E, Formula.satisfies_isCardinalMultiplication_iff(X,k,i) ∧
      Formula.satisfies_isCardinalMultiplication_iff(Y,j,p) ∧
      Formula.satisfies_isCardinalMultiplication_iff(E,c,p) ∧ countGap_sat_l(X,Y,E)⟫

namespace Mesh

theorem product_iff (hr : UnitReal_d pairs w r) (hs : UnitReal_d pairs w s)
    (ht : UnitReal_d pairs w t) (hw : M.IsOmega w) :
    ProductValue_d pairs w r s t ↔ ∃ c : Mesh Z hw, ∀ p : Mesh Z hw,
      Near (digit hr p * digit hs p) (digit ht p * p) (c*p) := by
  constructor
  · rintro ⟨a,ha,good⟩
    let c : Mesh Z hw := ⟨a,ha⟩
    refine ⟨c,?_⟩
    intro p
    obtain ⟨X,Y,E,hx,hy,he,ok⟩ := good _ p.mem _ _ _
      (digit_entry hr p) (digit_entry hs p) (digit_entry ht p)
    have ex := Structure.IsCardinalMultiplication.eq zf pairs hx (mul_spec (digit hr p) (digit hs p))
    have ey := Structure.IsCardinalMultiplication.eq zf pairs hy (mul_spec (digit ht p) p)
    have ee := Structure.IsCardinalMultiplication.eq zf pairs he (mul_spec c p)
    subst X Y E
    have h := (count_gap Z (digit ht p * p) (c*p) (digit hr p * digit hs p).small).mp ok
    rwa [size_self] at h
  rintro ⟨c,good⟩
  refine ⟨c.val,c.mem,?_⟩
  intro a ha k i j pk pi pj
  let p : Mesh Z hw := ⟨a,ha⟩
  rw [← digit_at hr (n := p) pk,← digit_at hs (n := p) pi,← digit_at ht (n := p) pj]
  refine ⟨_,_,_,mul_spec _ _,mul_spec _ p,mul_spec c p,?_⟩
  apply (count_gap Z (digit ht p * p) (c*p) (digit hr p * digit hs p).small).mpr
  rw [size_self]
  exact good p

theorem Near.cancel {a b c p : Mesh Z hw} (h : Near (a*p) (b*p) (c*p)) (pos : 0 < p) :
    Near a b c := by
  rw [Near,← add_mul,← add_mul] at h
  exact ⟨le_of_mul_le_mul_right h.1 pos,le_of_mul_le_mul_right h.2 pos⟩

theorem Near.times {a b c d e f p : Mesh Z hw}
    (h : Near a b c) (g : Near d e f) (dp : d ≤ p) (bp : b ≤ p) :
    Near (a*d) (b*e) ((c+f)*p) := by
  have h' := g.scale b
  rw [mul_comm d,mul_comm e] at h'
  apply ((h.scale d).trans h').weaken
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left dp c.nonneg)
    (mul_le_mul_of_nonneg_left bp f.nonneg)

theorem product_congr {r' s' t' : M.Domain} (hr : UnitReal_d pairs w r)
    (hs : UnitReal_d pairs w s) (ht : UnitReal_d pairs w t) (hr' : UnitReal_d pairs w r')
    (hs' : UnitReal_d pairs w s') (ht' : UnitReal_d pairs w t') (hw : M.IsOmega w)
    (ar : ValueEq_d M r r') (as' : ValueEq_d M s s') (at' : ValueEq_d M t t')
    (h : ProductValue_d pairs w r s t) : ProductValue_d pairs w r' s' t' := by
  obtain ⟨c,ok⟩ := (product_iff (Z := Z) hr hs ht hw).mp h
  apply (product_iff (Z := Z) hr' hs' ht' hw).mpr
  refine ⟨1+1+c+1,?_⟩
  intro p
  have h₁ := (close_digit hr hr' ar p).symm.times (close_digit hs hs' as' p).symm
    (digit_le hs' p) (digit_le hr p)
  rw [add_mul,add_mul (1+1)]
  exact (h₁.trans (ok p)).trans ((close_digit ht ht' at' p).scale p)

end Mesh
end InfinitaryCombinatorics.Formalizations.UniversalNull.Samples
