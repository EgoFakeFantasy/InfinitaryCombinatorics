import Formalizations.UniversalNull.Birth
import YesMetaZFC.Model.Forcing.Stage.Generic
import YesMetaZFC.Model.Forcing.CCC.Basic

/-! A history of pointed diagrams records a chosen condition and auxiliary
arrow data. The allowed moves may depend on the entire preceding history.
No uniqueness of witnesses to a diagram embedding is needed. -/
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

section
variable (M : Structure.{u})
set_predicate Point_d / point_m (t q) in M := ⟪∃ m, kpair_sat_l(t,q,m)⟫

set_predicate Turn_d / turn_m (a I J i x) in M :=
  ⟪x ∈ I ∧ ∃ n ∈ a, ∃ b, kpair_sat_l(b,n,x) ∧ entry_sat_l(b,i,J)⟫

set_predicate Fresh_d / fresh_m (B R z H U s i x t) in M :=
  ⟪entry_sat_l(s,t,H) ∧ ∃ p ∈ B, Point_d(t,p) ∧ entry_sat_l(x,p,U) ∧
    ∀ j ∈ i, ∀ l q, entry_sat_l(j,l,s) → Point_d(l,q) →
      entry_sat_l(x,q,U) → ¬ cmp_sat_l(B,R,z,p,q)⟫
end

section
variable (L₀ : kpair_convention_l.Interpretation M) (ext : Extensional M)

set_predicate Play_d / play_m (t s U H J I a z R B) bound in M using L₀,ext :=
  ⟪entry_sat_l(s,t,H) ∧ ∀ i x, Formula.satisfies_isSequenceOfLength_iff(s,i) →
    turn_sat_l(a,I,J,i,x) → (∃ u, fresh_sat_l(B,R,z,H,U,s,i,x,u)) →
      fresh_sat_l(B,R,z,H,U,s,i,x,t)⟫

set_predicate History_d / history_m (H s i) in M using L₀ :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(s,i) ∧ ∀ j ∈ i, ∀ t, entry_sat_l(j,t,s) →
    ∃ u, Formula.satisfies_isRestriction_iff(u,s,j) ∧ entry_sat_l(u,t,H)⟫

/-- At each prefix a coherent continuation exists. In particular the
projected stages at the end can be strengthened at any earlier turn
by composing that turn's arrows. -/
set_predicate Strategy_d / strategy_m (D S d a H) in M using L₀,ext :=
  ⟪∀ i s, (i ∈ a ∨ i = a) → History_d(H,s,i) →
    ∃ e ∈ D, entry_sat_l(e,d,S) ∧ (i ∈ a → ∃ t, entry_sat_l(s,t,H)) ∧
      ∀ j ∈ i, ∀ t, entry_sat_l(j,t,s) →
        (∃ g ∈ D, entry_sat_l(e,g,S) ∧ ∃ p ∈ g, point_sat_l(t,p)) ∧
        ∀ v, Formula.satisfies_isRestriction_iff(v,s,j) →
          ∀ g ∈ D, entry_sat_l(g,e,S) → ∀ q ∈ g, ∃ r, entry_sat_l(v,r,H) ∧ point_sat_l(r,q)⟫
end

theoremₛ point_unique (h : Point_d M t p) (g : Point_d M t q) : p = q := by
  obtain_dep ⟨_,hp⟩ := h
  obtain_dep ⟨_,hq⟩ := g
  exact (kpair_injective_l M hp hq).1

theoremₛ turn_unique (hj : M.IsSetInjectionFromTo pairs J X a)
    (h : Turn_d M a I J i x) (g : Turn_d M a I J i y) : x = y := by
  obtain_dep ⟨_,_,_,b,hb,bi⟩ := h
  obtain_dep ⟨_,_,_,c,hc,ci⟩ := g
  exact (kpair_injective_l M (hj.2 b c i bi ci ▸ hb) hc).2

theoremₛ play_sequence (hw : M.IsOmega w) (oa : M.IsOrdinal a)
    (strat : Strategy_d pairs D S d a H)
    (hj : M.IsSetInjectionFromTo pairs J X a) (I U B R z : M.Domain) :
    ∃ s, History_d pairs H s a ∧ ∀ i, M.mem i a → ∀ t, ent i t s →
      ∃ u, M.IsRestrictionOf pairs u s i ∧ ∀ x, Turn_d M a I J i x →
        (∃ r, Fresh_d M B R z H U u i x r) → Fresh_d M B R z H U u i x t := by
  let η : Env M 8 := ⟨fun i => [U,H,J,I,a,z,R,B].get i, fun _ => B⟩
  let φ : BinarySchema 8 := {code := closedₛ[play_m_freeClosed] play_m}
  have read s t : φ.denote η s t ↔ Play_d pairs t s U H J I a z R B :=
    readₛ play_sat_l pairs Z.1 ((η.push s).push t)
  have hist {i s} (run : M.IsRecursiveSequence pairs (φ.denote η) s i) :
      History_d pairs H s i := by
    refine ⟨run.1,?_⟩
    intro j hj t jt
    obtain_dep ⟨u,cut,go⟩ := run.2 j hj t jt
    exact ⟨u,cut,((read u t).mp go).1⟩
  have step i s (hi : M.mem i a) (run : M.IsRecursiveSequence pairs (φ.denote η) s i) :
      ∃ t, φ.denote η s t := by
    obtain_dep ⟨_,_,_,move,_⟩ := strat i s (.inl hi) (hist run)
    have eq k (len : M.IsSequenceOfLength pairs s k) : k = i :=
      Z.1.eq_of_same_members _ _ fun j => (len.2.2 j).trans (run.1.2.2 j).symm
    by_cases h : ∃ x, Turn_d M a I J i x ∧ ∃ t, Fresh_d M B R z H U s i x t
    · obtain_dep ⟨x,hx,t,ft⟩ := h
      refine ⟨t,(read s t).mpr ⟨ft.1,?_⟩⟩
      intro k y len hy _
      obtain rfl := eq k len
      exact turn_unique Z hj hx hy ▸ ft
    obtain_dep ⟨t,st⟩ := move hi
    refine ⟨t,(read s t).mpr ⟨st,?_⟩⟩
    intro k y len hy fresh
    obtain rfl := eq k len
    exact (h ⟨y,hy,fresh⟩).elim
  obtain_dep ⟨s,hs⟩ := ZFC.transfinite_dependent_choice_l pairs Z hw oa φ η step
  refine ⟨s,hist hs,?_⟩
  intro i hi t it
  obtain_dep ⟨u,res,go⟩ := hs.2 i hi t it
  have len : M.IsSequenceOfLength pairs u i := by
    refine ⟨oa.mem hi,⟨res.1,fun j a b ja jb =>
      hs.1.2.1.2 j a b ((res.2 j a).mp ja).2 ((res.2 j b).mp jb).2⟩,?_⟩
    intro j
    exact ⟨fun hj => ((hs.1.2.2 j).mp (oa.transitive i hi j hj)).imp
      fun v jv => (res.2 j v).mpr ⟨hj,jv⟩,fun ⟨v,jv⟩ => ((res.2 j v).mp jv).1⟩
  exact ⟨u,res,fun x => ((read u t).mp go).2 i x len⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Preparation
