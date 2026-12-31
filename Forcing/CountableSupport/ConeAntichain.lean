import VerticalSmall
import ConeSystems

/-! From local forced cutoffs to one ground cutoff via an internal maximal antichain. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace Cones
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

section
variable (M : Structure.{u})

set_predicate Trials_d / trials_m (D V X E W) in M :=
  ⟪(∀ p ∈ D, ∃ q ∈ D, entry_sat_l(q,p,V) ∧ ∃ i ∈ X, entry_sat_l(q,i,W)) ∧
    (∀ p ∈ D, ∀ i ∈ X, ∀ j ∈ X, entry_sat_l(i,j,E) → entry_sat_l(p,i,W) → entry_sat_l(p,j,W)) ∧
    (∀ p ∈ D, ∀ i ∈ X, (∀ q ∈ D, entry_sat_l(q,p,V) →
      ∃ r ∈ D, entry_sat_l(r,q,V) ∧ entry_sat_l(r,i,W)) → entry_sat_l(p,i,W)) ∧
    (∀ p ∈ D, ∀ q ∈ D, entry_sat_l(q,p,V) →
      ∀ i ∈ X, entry_sat_l(p,i,W) → entry_sat_l(q,i,W))⟫
end

/-- Select a single index for every condition. The antichain
need only be small relative to the directedness of the index set.
A trial p W i means p forces that i is a sufficient cutoff. -/
theoremₛ uniform (k : ord κ) (O : order D V D)
    (cc : Matrix.ChainAt_d pairs κ D V) (dir : Directed_d pairs X E κ)
    (h : Trials_d M D V X E W) : ∃ j, M.mem j X ∧ ∀ p, M.mem p D → ent p j W := by
  obtainₛ T,good := ⟪p ∈ D | ∃ i ∈ X, entry_sat_l(p,i,W)⟫
  obtain_dep ⟨A,sub,ant,maximal⟩ := antichain_subset_l Z O T
  let ρ := (Definable.nilEnv D).push W
  let φ : BinarySchema 1 := { code := closedₛ entry_m (.bound 1) .newest (.bound 2) }
  have rel p i : φ.denote ρ p i ↔ ent p i W :=
    readₛ entry_sat_l M Z.1 ((ρ.push p).push i) (.bound 1) .newest (.bound 2)
  obtain_dep ⟨f,ff,pick⟩ := ZFC.uniformize_formula_l pairs Z φ ρ (X := A) (Y := X) (by
    intro p hp
    obtain_dep ⟨i,hi,pi⟩ := ((good p).mp (sub p hp)).2
    exact ⟨i,hi,(rel p i).mpr pi⟩)
  obtain_dep ⟨μ,hm,size⟩ := cc A ant
  obtain_dep ⟨Y,ran⟩ := ZF.exists_range_of_setFunction zf pairs ff.1 ff.2.1
  have into : M.MemberSubset Y X := by
    intro i hi
    obtain_dep ⟨p,pi⟩ := (ran i).mp hi
    exact ff.output_mem_of_pairMember pi
  obtain_dep ⟨j,hj,upper⟩ := dir μ hm Y into (small_range Z (k.mem hm) size ff.1 ff.2.1 ran)
  refine ⟨j,hj,fun p hp => h.2.2.1 p hp j hj ?_⟩
  intro q hq _
  obtain_dep ⟨s,hs,sq,yes⟩ := h.1 q hq
  obtain_dep ⟨t,ht,r,rs,rt⟩ := maximal s ((good s).mpr ⟨hs,yes⟩) hs (Matrix.nz Z hs)
  have td := ((good t).mp (sub t ht)).1
  obtain_dep ⟨i,hi,ti⟩ := ff.2.2 t ht
  have tj := h.2.1 t td i hi j hj (upper i ((ran i).mpr ⟨t,ti⟩)) ((rel t i).mp (pick t i ti))
  exact ⟨r,rs.1,O.trans r s q rs.1 hs hq rs.2.2 sq,h.2.2.2 t td r rs.1 rt j hj tj⟩

variable (I : kpair_convention_l.Interpretation M) in
set_predicate UniformLaw_d / uniformLaw_m () in M using I :=
  ⟪∀ κ D V X E W, Formula.satisfies_isOrdinal_iff(κ) → cond_order_sat_l(D,V,D) →
    Matrix.chainAt_sat_l(κ,D,V) → Directed_d(X,E,κ) → Trials_d(D,V,X,E,W) →
    ∃ j ∈ X, ∀ p ∈ D, entry_sat_l(p,j,W)⟫

noncomputable def uniformLaw : Sentence := ⟨uniformLaw_m,uniformLaw_m_freeClosed⟩

theoremₛ derives_uniform : Derives ZFC uniformLaw := by
  apply Values.derive_on_countable_grounds
  intro N C _ _ η
  exact (uniformLaw_sat_l (pairing C) C.1 η).mpr fun _ _ _ _ _ _ => uniform C

end Cones
end InfinitaryCombinatorics.CountableSupport
