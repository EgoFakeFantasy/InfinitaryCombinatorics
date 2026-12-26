import MorassTwoContinuous
import MorassTwoFiniteTowers

/-! # Towers with a specified last upper index

Use the same lower and upper tables for all shorter truncations.
An extension must keep every cell through the indicated upper index
and every lower cell through its endpoint. No normalized choice of
codes outside these two intervals is required.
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


set_predicate Through_d / morassTwoThrough_m (j U T) in M :=
  ⟪∀ i, Le_d(i,j) → ∀ x A, Cell_d(T,i,x,A) ↔ Cell_d(U,i,x,A)⟫

set_predicate Keeps_d / morassTwoKeeps_m (D U j E T) in M :=
  ⟪Through_d(j,U,T) ∧ ∀ a A, Cell_d(U,j,a,A) → Through_d(a,D,E)⟫

set_predicate KeepsPast_d / morassTwoKeepsPast_m (R H E T) in M :=
  ⟪∀ j ∈ H, ∀ D U, Cell_d(R,j,D,U) → Keeps_d(D,U,j,E,T)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate TowerAt_d / morassTwoTowerAt_m (κ D U j) in M using I :=
  ⟪∃ N H a, Tower_d(κ,D,N,U,H,j,a) ∧ Spans_d(D,U,H)⟫

theoremₛ Through_d.copies (h : Through_d j U T) (Z : M.Models ZF) (s : M.SuccessorOf H j) :
    Copies_d H U T := fun _ l => h _ ((Le_d.pred Z s).mp l)

theoremₛ Copies_d.through (h : Copies_d H U T) (Z : M.Models ZF) (s : M.SuccessorOf H j) :
    Through_d j U T := fun _ l => h _ ((Le_d.pred Z s).mpr l)

theoremₛ Through_d.join (p : Through_d i U V) (q : Through_d j V T)
    (ij : Le_d i j) (oj : M.IsOrdinal j) : Through_d i U T :=
  fun _ l _ _ => (q _ (l.trans ij oj) _ _).trans (p _ l _ _)

theoremₛ Through_d.append (p : Through_d j U T) (t : Morass.Table_d U H) (jh : M.mem j H)
    (c : Cell_d U j a A) : Append_d U j T a A := by
  refine ⟨fun _ l => p _ (.inr l),?_⟩
  intro b B
  apply (p _ (.inl rfl) _ _).trans
  exact ⟨fun m => t.eq jh m c,fun ⟨e,f⟩ => e.symm ▸ f.symm ▸ c⟩

theoremₛ Keeps_d.ident (D U j : M.Domain) : Keeps_d D U j D U :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ _ _ _ _ _ => Iff.rfl⟩

theoremₛ Keeps_d.copies (p : Keeps_d D U j E T)
    (s : Tower_d (pairs Z) κ D N U H j a) : Copies_d N D E ∧ Copies_d H U T := by
  obtain ⟨_,na,_,_,_,hj,_,⟨_,c⟩,_⟩ := s
  exact ⟨(p.2 _ _ c).copies Z na,p.1.copies Z hj⟩

theoremₛ Tower_d.width (s : Tower_d (pairs Z) κ D N U H j a)
    (ij : Le_d i j) : ∃ b B, Cell_d U i b B := by
  obtain ⟨_,_,_,_,_,hj,old,_⟩ := s
  exact old.1.cell ((Le_d.pred Z hj).mpr ij)

theoremₛ TowerAt_d.last (s : TowerAt_d (pairs Z) κ D U j) : ∃ a A, Cell_d U j a A := by
  obtain ⟨_,_,_,t,_⟩ := s
  exact t.width (.inl rfl)

theoremₛ TowerAt_d.top (s : TowerAt_d (pairs Z) κ D U j) (c : Cell_d U j a A) :
    ∃ N H, Tower_d (pairs Z) κ D N U H j a ∧ Spans_d D U H := by
  obtain ⟨N,H,b,t,sp⟩ := s
  have h := t
  obtain ⟨_,_,_,_,_,hj,o,⟨_,z⟩,_⟩ := h
  obtain ⟨rfl,_⟩ := o.1.eq hj.predecessor_mem c z
  exact ⟨N,H,t,sp⟩

theoremₛ TowerAt_d.ord (s : TowerAt_d (pairs Z) κ D U j) : M.IsOrdinal j := by
  obtain ⟨_,_,_,⟨_,_,_,_,oh,hj,_⟩,_⟩ := s
  exact oh.mem hj.predecessor_mem

theoremₛ TowerAt_d.mono (s : TowerAt_d (pairs Z) κ D U j) (ij : Le_d i j)
    (ci : Cell_d U i x X) (cj : Cell_d U j a A) : Le_d x a := by
  obtain ⟨_,_,⟨_,_,_,_,_,hj,o,_⟩,sp⟩ := s.top cj
  rcases ij with rfl|ij
  · exact .inl (o.1.eq hj.predecessor_mem ci cj).1
  exact .inr (sp _ hj.predecessor_mem _ ij _ _ _ _ ci cj).1

theoremₛ Keeps_d.compose (p : Keeps_d D U i E V) (q : Keeps_d E V j G T)
    (s : TowerAt_d (pairs Z) κ E V j) (ij : Le_d i j) : Keeps_d D U i G T := by
  refine ⟨p.1.join q.1 ij s.ord,?_⟩
  intro x X c
  obtain ⟨a,A,cj⟩ := s.last
  obtain ⟨_,_,⟨_,_,_,_,_,hj,o,_⟩,_⟩ := s.top cj
  exact (p.2 _ _ c).join (q.2 _ _ cj) (s.mono ij ((p.1 _ (.inl rfl) _ _).mpr c) cj)
    (o.ord hj.predecessor_mem cj)

/-- Prefixes can use the original graphs, including their harmless
off-domain entries. -/
theoremₛ tower_at (on' : M.IsOrdinal N) (d : Diagram_d D N)
    (n : NarrowLevels_d D N κ) (oh : M.IsOrdinal H) (old : Stages_d D U H)
    (sp : Spans_d D U H) (light : ∀ j, M.mem j H → Light_d (pairs Z) κ U j)
    (ih : M.mem i H) (ci : Cell_d U i b B) (bn : M.mem b N) (small : M.mem b κ) :
    TowerAt_d (pairs Z) κ D U i := by
  obtain ⟨L,ol,li⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (oh.mem ih)
  obtain ⟨K,_,kb⟩ := KP.ordinal_successor_l (ZF.modelsKP Z) (old.ord ih ci)
  have sub : M.MemberSubset L H := fun _ m =>
    ((Le_d.pred Z li).mp m).inside oh ih
  have low : M.MemberSubset K N := fun _ m =>
    ((Le_d.pred Z kb).mp m).inside on' bn
  refine ⟨K,L,b,⟨small,kb,⟨⟨fun _ m => d.1.1 _ (low _ m),
    fun _ m => d.1.2 _ (low _ m)⟩,fun _ m => d.2 _ (low _ m)⟩,
    fun _ m => n _ (low _ m),ol,li,⟨?_,fun _ m => old.2 _ (sub _ m)⟩,
    ⟨_,ci⟩,?_,fun _ m => light _ (sub _ m)⟩,fun _ m => sp _ (sub _ m)⟩
  · exact ⟨fun _ m => old.1.1 _ (sub _ m),fun _ m => old.1.2 _ (sub _ m)⟩
  intro x xl y Y c
  apply (Le_d.pred Z kb).mpr
  rcases pred_cases Z li xl with rfl|xi
  · exact .inl (old.1.eq ih c ci).1
  exact .inr (sp _ ih _ xi _ _ _ _ c ci).1

theoremₛ TowerAt_d.prefix (s : TowerAt_d (pairs Z) κ D U j) (ij : Le_d i j) (ok : M.IsOrdinal κ) :
    TowerAt_d (pairs Z) κ D U i := by
  obtain ⟨N,H,a,⟨ak,na,d,n,oh,hj,old,_,below,light⟩,sp⟩ := s
  have ih := (Le_d.pred Z hj).mpr ij
  obtain ⟨_,_,ci⟩ := old.1.cell ih
  have bn := below _ ih _ _ ci
  exact tower_at (KP.successor_isOrdinal (ZF.modelsKP Z) (ok.mem ak) na) d n oh old sp light
    ih ci bn (((Le_d.pred Z na).mp bn).inside ok ak)

theoremₛ TowerStep_d.keeps (p : TowerStep_d (pairs Z) κ D N U H j a i t E K T L b m)
    (s : Tower_d (pairs Z) κ D N U H j a) : Keeps_d D U j E T := by
  obtain ⟨_,na,_,_,_,hj,o,⟨_,c⟩,_⟩ := s
  obtain ⟨⟨_,_,_,_,_,cp,_⟩,_,⟨_,add,_⟩,_⟩ := p
  refine ⟨Copies_d.through add.1 Z hj,?_⟩
  intro x A v
  obtain ⟨rfl,_⟩ := o.1.eq hj.predecessor_mem v c
  exact cp.through Z na

theoremₛ TowerStep_d.towerAt (p : TowerStep_d (pairs Z) κ D N U H j a i t E K T L b m)
    (base : Base Z ω κ) (s : Tower_d (pairs Z) κ D N U H j a) (sp : Spans_d D U H) :
    TowerAt_d (pairs Z) κ E T H := ⟨K,L,b,p.2.2.2,p.spans s base sp⟩

end InfinitaryCombinatorics.Jensen.MorassTwo
