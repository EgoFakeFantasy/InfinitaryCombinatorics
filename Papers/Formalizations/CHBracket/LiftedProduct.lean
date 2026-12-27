import Formalizations.CHBracket.LiftedRun

/-!
# Products over the common root

The first coordinate always runs through the full first ultrapower
forcing. Only the second coordinate is cut back.
-/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
open Set Filter Cardinal
open scoped Classical
open YesMetaZFC YesMetaZFC.SetTheory Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open Axiomatization Axiomatization.Inside
namespace Relative

namespace Alternating
open InfinitaryCombinatorics.CountableSupport
open YesMetaZFC.Model.Forcing.Internal
variable {S : Structure.{1}} (Z : S.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "pairs" => kpair_interpretation_l S (And.left Z) (KP.exists_pair (ZF.modelsKP zf))

namespace Cuts
variable {w κ : S.Domain}

set_predicate Product_d / product_m (k B R L γ i r s) in S :=
  ⟪r ∈ B ∧ Level_d(k,B,L,i,s) ∧
    ∃ a ∈ B, Restrict_d(k,B,R,L,γ,r,a) ∧ Restrict_d(k,B,R,L,γ,s,a)⟫

set_predicate Window_d / window_m (γ k i) in S :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(γ,i) ∨ γ ∈ i) ∧
    (Formula.satisfies_extensionalEq_iff_eq(i,k) ∨ i ∈ k)⟫

namespace Lifted
variable (T : Lifted S κ w) {i j p q r s x y a b c : S.Domain}

abbrev Window (i) := Window_d (S := S) κ T.κ₁ i
abbrev Product (i r s) :=
  Product_d (S := S) T.κ₁ T.first.B T.first.R T.first.L κ i r s
abbrev Hat (r s p) := T.second.Meet (T.σ s) r p

theorem start : T.Window κ := ⟨.inl rfl,.inr T.move⟩
theorem finish : T.Window T.κ₁ := ⟨.inr T.move,.inl rfl⟩

theorem σ_after (u : T.Window i) : T.κ₁ = T.σ i ∨ S.mem T.κ₁ (T.σ i) := by
  rw [← T.σ_root]
  exact u.1.imp (congrArg T.σ) (T.σ_mem T.start.2 u.2).mp

theorem promote (v : T.Window j) (l : i = j ∨ S.mem i j)
    (d : T.Product i r s) : T.Product j r s :=
  ⟨d.1,T.first.level_mono v.2 l d.2.1,d.2.2⟩

theorem product_base : T.Product κ r s ↔ T.first.Has r ∧ T.first.Cut κ r s := by
  constructor
  · rintro ⟨hr,t,a,_,p,q⟩
    exact ⟨hr,T.first.unique q (T.first.self t) ▸ p⟩
  exact fun ⟨m,t⟩ => ⟨m,t.1,s,t.1.1,t,T.first.self t.1⟩

theorem product_cut (u : T.Window j) (d : T.Product i r s)
    (g : T.first.Cut j s a) : T.Product j r a := by
  obtain ⟨m,l,t,h,e,f⟩ := d
  exact ⟨m,g.1,t,h,e,T.first.past u.2 u.1 l.1 g f⟩

theorem product_lift (u : T.Window i) (v : T.Window j) (l : j = i ∨ S.mem j i)
    (d : T.Product i r s) (g : T.first.Cut j s a)
    (e : T.Product j x y) (h : T.first.Le y a) :
    ∃ z, T.Product i x z ∧ T.first.Meet s y z ∧ T.first.Cut j z y := by
  obtain ⟨z,t,f⟩ := T.first.extend v.2 d.2.1.1 g e.2.1 h
  obtain ⟨hx,b,c,k,m,n⟩ := e
  have level := T.first.at_level u.2 d.2.1 (T.first.level_mono u.2 l b) t
  exact ⟨z,⟨hx,level,c,k,m,T.first.compose v.2 v.1 t.1 f n⟩,t,f⟩

theorem hat (d : T.Product i r s) : ∃ p, T.Hat r s p := by
  obtain ⟨m,n,t,_,h,g⟩ := d
  obtain ⟨p,a,_⟩ := T.second.extend (.inr T.move₂) (T.σ_condition n.1)
    (T.σ_restrict n.1 g) ((T.upper _).mp m) ((T.upper_order m h.1.1).mp h.2.1)
  exact ⟨p,a⟩

theorem hat_base (d : T.Product κ r s) : T.Hat r s r := by
  obtain ⟨m,h⟩ := T.product_base.mp d
  have eq := T.σ_fix (T.root_small h)
  have y := T.on_first m
  exact ⟨y,eq.symm ▸ (T.upper_order m h.1.1).mp h.2.1,T.second.refl y,fun _ _ _ k => k⟩

theorem hat_level (u : T.Window i) (d : T.Product i r s) (t : T.Hat r s p) :
    T.second.Level (T.σ i) p :=
  T.second.at_level (T.σ_valid u.2) (T.σ_level u.2 d.2.1)
    (T.second.level_mono (T.σ_valid u.2) (T.σ_after u) ((T.upper _).mp d.1)) t

theorem hat_mono (d : T.Product i r s) (e : T.Product j x y) (t : T.Hat r s p) (a : T.Hat x y q)
    (l : T.first.Le r x) (m : T.first.Le s y) : T.second.Le p q :=
  a.2.2.2 _ t.1 (T.second.trans t.1 (T.σ_condition d.2.1.1) (T.σ_condition e.2.1.1)
    t.2.1 ((T.σ_order d.2.1.1 e.2.1.1).mp m))
      (T.second.trans t.1 (T.on_first d.1) (T.on_first e.1) t.2.2.1 ((T.upper_order d.1 e.1).mp l))

theorem hat_cut (v : T.Window j) (d : T.Product i r s) (t : T.Hat r s p)
    (g : T.first.Cut j s a) (b : T.Hat r a q) :
    T.second.Cut (T.σ j) p q :=
  T.second.restrict_meet (T.σ_valid v.2) (T.σ_condition d.2.1.1)
    (T.second.level_mono (T.σ_valid v.2) (T.σ_after v) ((T.upper _).mp d.1))
    t (T.σ_cut v.2 d.2.1.1 g) b

end Lifted
end Cuts
end Alternating
end Relative
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical.Ramsey
end
