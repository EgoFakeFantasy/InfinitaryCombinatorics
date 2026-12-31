import EDIndices
import PromiseFilter

/-! One side promise represents all digits occurring on an ultrafilter-large set. At a coordinate without such a digit use its index. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Guardrail.Eventual
open Matrix Submatrix
open YesMetaZFC.SetTheory.Internal
variable {w A B C D E F G H I J K L P Q R S T U V W X Y Z' t r s u v p q x y z a b c d e f g h k l m n i j α β γ δ ν N χ o ω μ θ κ ψ ρ σ τ η ι ε ξ ζ : M.Domain}
local_alias "card" => M.CardinalLessOrEqual pairs
local_alias "ent" => Entry_d M
local_alias "func" => M.IsSetFunctionFromTo pairs
local_alias "ord" => M.IsOrdinal
local_alias "order" => Cond_order_d M
local_alias "cmp" => Cmp_d M
variable {Ω : M.Domain → Prop}
local_alias "cut" => fun a => M.mem a B ∧ Ω a
local_alias "small" => extension_l M zf B R B (fun a => M.mem a B ∧ Ω a)
local_alias "large" => extension_l M zf D V D Ω

variable {A' B' R' V' C' D' P' Q' S' T' F' G' X' Y' N' : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs
open FilterZF Stem.Limit
local_alias "mark" => Bounding.Mark_d M
section
variable (M : Structure.{u})

set_predicate Fiber_d / fiber_m (D f n y k) in M :=
  ⟪∃ j g, entry_sat_l(k,j,f) ∧ entry_sat_l(j,g,D) ∧ entry_sat_l(n,y,g)⟫

set_predicate Frequent_d / frequent_m (D f U n y) in M :=
  ⟪∃ B ∈ U, ∀ k ∈ B, Fiber_d(D,f,n,y,k)⟫

set_predicate Digit_d / digit_m (w D f U n z) in M :=
  ⟪∀ y ∈ w, Frequent_d(D,f,U,n,y) → Formula.satisfies_extensionalEq_iff_eq(y,z)⟫

set_predicate Protects_d / protects_m (w D f U g) in M :=
  ⟪∀ n ∈ w, ∀ y ∈ w, ¬ entry_sat_l(n,y,g) →
    ∃ B ∈ U, ∀ k ∈ B, ¬ Fiber_d(D,f,n,y,k)⟫
end

theoremₛ forced_digit (filter : Free pairs w U) (seq : func f w μ)
    (hist : M.IsSequenceOfLength pairs D i)
    (valid : ∀ j g, ent j g D → func g w w)
    (a : Frequent_d M D f U n x) (b' : Frequent_d M D f U n y) : x = y := by
  obtain_dep ⟨A,ha,l⟩ := a
  obtain_dep ⟨B,hb,r⟩ := b'
  obtain_dep ⟨C,hc,ca,cb⟩ := filter.ultra.1.2.2.2 A B ha hb
  obtain_dep ⟨k,hk⟩ := filter.ultra.2.1 C hc
  obtain_dep ⟨j,g,kj,jg,nx⟩ := l k (ca k hk)
  obtain_dep ⟨s,v,ks,sv,ny⟩ := r k (cb k hk)
  have eq := seq.1.2 k j s kj ks
  subst s
  have eq' := hist.2.1.2 j g v jg sv
  subst v
  exact (valid j g jg).1.2 n x y nx ny

theoremₛ promise_limit (filter : Free pairs w U) (seq : func f w μ)
    (hist : M.IsSequenceOfLength pairs D i)
    (valid : ∀ j g, ent j g D → func g w w) :
    ∃ g, func g w w ∧ Protects_d M w D f U g := by
  let ρ := ((((Definable.nilEnv w).push w).push D).push f).push U
  let φ : BinarySchema 4 := {
    code := closedₛ digit_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel n z : φ.denote ρ n z ↔ Digit_d M w D f U n z :=
    readₛ digit_sat_l M Z.1 ((ρ.push n).push z)
      (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨g,fg,law⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := w) (Y := w) (by
    intro n hn
    by_cases some : ∃ y, M.mem y w ∧ Frequent_d M D f U n y
    · obtain_dep ⟨z,hz,yes⟩ := some
      exact ⟨z,hz,(rel n z).mpr fun _ _ hit => forced_digit Z filter seq hist valid hit yes⟩
    exact ⟨n,hn,(rel n n).mpr fun y hy hit => (some ⟨y,hy,hit⟩).elim⟩)
  refine ⟨g,fg,?_⟩
  intro n hn y hy no
  obtain_dep ⟨z,_,nz'⟩ := fg.2.2 n hn
  obtainₛ P,pow := ⟪𝒫(w)⟫
  obtainₛ B,cut := ⟪k ∈ w | Fiber_d(D,f,n,y,k)⟫
  obtainₛ E,neg := ⟪k ∈ w | k ∉ B⟫
  have large := maximal_decides_d kp pow filter.ultra (fun k hk => ((cut k).mp hk).1) neg
  refine ⟨E,large.resolve_left (fun hb => ?_),fun k hk hit =>
    ((neg k).mp hk).2 ((cut k).mpr ⟨((neg k).mp hk).1,hit⟩)⟩
  have same := (rel n z).mp (law n z nz') y hy ⟨B,hb,fun k hk => ((cut k).mp hk).2⟩
  exact no (same.symm ▸ nz')

end Guardrail.Eventual
end InfinitaryCombinatorics.CountableSupport
