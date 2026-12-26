import MorassTwoTowerRun

/-! # One pair of tables for every stage below κ

The same two internal sets realize all stages. Starting with any
tower that contains all left branches, the construction preserves
every old cell and implements the request table at later successors.
It produces direct rows at all later limit indices strictly below κ.
No assertion is made about the unbounded upper target at κ.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.MorassTwo
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width
open InfinitaryCombinatorics.Jensen.Square
open InfinitaryCombinatorics.Jensen.Fine (Same_d)
open InfinitaryCombinatorics.Jensen.Morass

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


section
variable (I : kpair_convention_l.Interpretation M)

set_predicate TowerExtension_d / morassTwoTowerExtension_m (κ P D U j E T) in M using I :=
  ⟪ProperTables_d(κ,E,T) ∧ Keeps_d(D,U,j,E,T) ∧
    ∀ k ∈ κ, j ∈ k → Respects_d(P,E,T,k)⟫

set_predicate LongTowersLaw_d / morassTwoLongTowersLaw_m () in M using I :=
  ⟪∀ ω κ, Formula.satisfies_isOmega_iff(ω) → ω ∈ κ → Formula.satisfies_isRegularCardinal_iff(κ) →
    (∀ P, ∃ D U, ProperTables_d(κ,D,U) ∧ ∀ j ∈ κ, TowerAt_d(κ,D,U,j) ∧ Respects_d(P,D,U,j)) ∧
    (∀ D U j P, TowerAt_d(κ,D,U,j) → ∃ E T, TowerExtension_d(κ,P,D,U,j,E,T)) ∧
    (∀ j ∈ κ, HasTower_d(κ,j))⟫

end

theoremₛ TowerAt_d.small (s : TowerAt_d (pairs Z) κ D U j) (ok : M.IsOrdinal κ) :
    M.mem j κ := by
  obtain ⟨_,_,_,⟨ak,_,_,_,oh,hj,t,⟨_,c⟩,_⟩,sp⟩ := s
  exact (sp.dominates Z oh t hj.predecessor_mem c).inside ok ak

theoremₛ ProperTables_d.tower (s : ProperTables_d (pairs Z) κ D U)
    (ok : M.IsOrdinal κ) (jk : M.mem j κ) : TowerAt_d (pairs Z) κ D U j := by
  obtain ⟨d,n,t,sp,c,l⟩ := s
  obtain ⟨_,_,v⟩ := t.1.cell jk
  have a := c.1 _ jk _ _ v
  exact tower_at ok d n ok t sp l jk v a a

theoremₛ TowerAt_d.extend (s : TowerAt_d (pairs Z) κ D U j) (base : Base Z ω κ)
    (P : M.Domain) : ∃ E T, TowerExtension_d (pairs Z) κ P D U j E T := by
  obtain ⟨R,h⟩ := TowerRun.exists_run s base P
  obtain ⟨E,T,v,past⟩ := h.chain.complete base
  have jk := s.small base.ord
  refine ⟨E,T,v,past _ jk _ _ (h.fixed _ jk (.inl rfl)),?_⟩
  intro k l m
  obtain ⟨_,_,c,t⟩ := h.chain.state _ l
  exact (h.rule _ l m _ _ c).copy t base.ord (past _ l _ _ c)

theoremₛ long_towers_initial (base : Base Z ω κ) (P : M.Domain) :
    ∃ D U, ProperTables_d (pairs Z) κ D U ∧
      (∃ e H A, (∀ x, ¬ M.mem x e) ∧ M.SuccessorOf H e ∧ Cell_d U e H A) ∧
      ∀ j, M.mem j κ → TowerAt_d (pairs Z) κ D U j ∧ Respects_d P D U j := by
  obtain ⟨e,D,N,U,H,empty,t⟩ := start_tower base
  have he := t.2.2.2.2.2.1
  have sp : Spans_d D U H := by
    intro j jh i ij
    rcases pred_cases Z he jh with rfl|je
    · exact (empty _ ij).elim
    exact (empty _ je).elim
  have s : TowerAt_d (pairs Z) κ D U e := ⟨N,H,H,t,sp⟩
  obtain ⟨E,T,h,keep,r⟩ := s.extend base P
  obtain ⟨A,c⟩ := t.2.2.2.2.2.2.2.1
  refine ⟨E,T,h,⟨e,H,A,empty,he,(keep.1 _ (.inl rfl) _ _).mpr c⟩,?_⟩
  intro j jk
  refine ⟨h.tower base.ord jk,?_⟩
  rcases base.ord.compare_eq_l Z.1 (s.small base.ord) jk with rfl|ej|je
  · intro _ _ _
    refine ⟨fun _ m => (empty _ m).elim,?_⟩
    intro lim
    obtain ⟨_,m⟩ := lim.2.1
    exact (empty _ m).elim
  · exact r _ jk ej
  exact (empty _ je).elim

theoremₛ long_towers (base : Base Z ω κ) (P : M.Domain) :
    ∃ D U, ProperTables_d (pairs Z) κ D U ∧
      ∀ j, M.mem j κ → TowerAt_d (pairs Z) κ D U j ∧ Respects_d P D U j := by
  obtain ⟨D,U,h,_,r⟩ := long_towers_initial base P
  exact ⟨D,U,h,r⟩

theoremₛ all_towers (base : Base Z ω κ) (jk : M.mem j κ) : HasTower_d (pairs Z) κ j := by
  obtain ⟨D,U,_,all⟩ := long_towers base κ
  obtain ⟨_,_,_,t,_⟩ := (all _ jk).1
  exact ⟨D,_,U,_,_,t⟩

def longTowers : Sentence := ⟨morassTwoLongTowersLaw_m,morassTwoLongTowersLaw_m_freeClosed⟩

theoremₛ longTowers_models (h : M.Models ZFC) : M.SatisfiesSentence longTowers := by
  let Z := ZFC.models_zf_l h
  rw [Structure.satisfiesSentence_iff]
  intro f
  apply (morassTwoLongTowersLaw_sat_l (pairs Z) Z.1 (⟨Fin.elim0,f⟩ : Env M 0)).mpr
  intro ω κ hw wk reg
  have base : Base Z ω κ := ⟨h,hw,wk,reg⟩
  exact ⟨long_towers base,fun _ _ _ P s => s.extend base P,fun _ m => all_towers base m⟩

theoremₛ longTowers_derives : Derives ZFC longTowers :=
  of_models (.zf .extensionality) fun _ => longTowers_models

theoremₛ longTowers_in_L_derives : Derives ZF (inL longTowers) :=
  in_L _ fun _ h => longTowers_models (js_zfc_l (lZF h) (h.2 _ .constructible))

end InfinitaryCombinatorics.Jensen.MorassTwo
