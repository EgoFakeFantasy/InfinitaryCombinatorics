import StrongGuessBase
import MorassSmallClub
import YesMetaZFC.SetTheory.Ideal.ClubNormal
import YesMetaZFC.SetTheory.Ideal.ClubLimits

/-! # Pressing down internal relations

For an internal relation it suffices that a regressive value is
available at stationarily many points. A fixed value is then
available stationarily often. In particular a relation with fewer
than θ possible values has a stationary fibre.
-/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.StrongGuessing
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open InfinitaryCombinatorics.Jensen.Square
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u
variable {M : Structure.{u}}
variable {ω κ θ α β γ δ ξ η ζ ι τ σ μ ν ρ a b c d e f g h i j k l m n o p q r s t u v w x y z
  A B C D E F G H I J K L N P Q R S T U V W X Y Z' a' b' c' d' e' f' g' h' i' j' k' x' y' z' : M.Domain}
variable {Z : M.Models ZF}


set_predicate Miss_d / missGuess_m (θ R i D) in M :=
  ⟪Oc_club_d(θ,D) ∧ ∀ z ∈ D, ¬ rd_entry0_sat_l(i,z,R)⟫

theoremₛ Context.press (ctx : Context Z ω κ θ) {P : M.Domain → M.Domain → Prop}
    (read : ∀ i z, Rd_entry_d i z R ↔ M.mem i θ ∧ M.mem z θ ∧ P i z)
    (often : ∀ D, Oc_club_d θ D → ∃ z, M.mem z D ∧ ∃ i, M.mem i z ∧ P i z) :
    ∃ i, M.mem i θ ∧ ∀ D, Oc_club_d θ D → ∃ z, M.mem z D ∧ P i z := by
  let I := pairs Z
  apply Classical.byContradiction
  intro no
  let φ : BinarySchema 2 := {code := closedₛ missGuess_m (.bound 2) (.bound 3) (.bound 1) .newest}
  let ρ : Env M 2 := ⟨Fin.cases θ (fun _ => R),fun _ => θ⟩
  have value i D : φ.denote ρ i D ↔ Miss_d θ R i D := readₛ missGuess_sat_l Z.1 ..
  have total (i) (m : M.mem i θ) : ∃ D, φ.denote ρ i D := by
    apply Classical.byContradiction
    intro n
    exact no ⟨i,m,fun D d => Classical.byContradiction fun bad =>
      n ⟨D,(value _ _).mpr ⟨d,fun z a e => bad ⟨z,a,((read _ _).mp e).2.2⟩⟩⟩⟩
  obtain ⟨_,G,g,pick⟩ := ZFC.collect_choice_l I ctx.choice φ ρ θ total
  have avoid (i D) (e : Rd_entry_d i D G) := (value _ _).mp (pick i D e)
  obtain ⟨D,d,h⟩ := oc_diagonal_club_l I Z ctx.hw ctx.top.wk ctx.top.reg
    (fn0_of_function_l (ZF.modelsKP Z) g) (fun i E e => (avoid i E e).1)
  obtain ⟨z,m,i,k,p⟩ := often D d
  have it := ctx.ht.1.transitive _ (d.1.1 _ m) _ k
  obtain ⟨E,_,e⟩ := g.2.2 i it
  exact (avoid i E e).2 z (((h _).mp m).2 i E k e) ((read i z).mpr ⟨it,d.1.1 _ m,p⟩)

theoremₛ Context.press_small (ctx : Context Z ω κ θ) {P : M.Domain → M.Domain → Prop}
    (read : ∀ i z, Rd_entry_d i z R ↔ M.mem i θ ∧ M.mem z θ ∧ M.mem i κ ∧ P i z)
    (often : ∀ D, Oc_club_d θ D → ∃ z, M.mem z D ∧ ∃ i, M.mem i κ ∧ P i z) :
    ∃ i, M.mem i κ ∧ ∀ D, Oc_club_d θ D → ∃ z, M.mem z D ∧ P i z := by
  obtain ⟨B,b,h⟩ := oc_tail_club_l (ZF.modelsKP Z) ctx.top.lim ctx.kt
  have step (D) (d : Oc_club_d θ D) :
      ∃ z, M.mem z D ∧ ∃ i, M.mem i z ∧ M.mem i κ ∧ P i z := by
    obtain ⟨E,e,k⟩ := oc_inter_club_l (pairs Z) Z ctx.hw ctx.top.wk ctx.top.reg d b
    obtain ⟨z,m,i,l,p⟩ := often E e
    obtain ⟨a,g⟩ := (k _).mp m
    exact ⟨z,a,i,(ctx.ht.1.mem (e.1.1 _ m)).transitive _ ((h _).mp g).2 _ l,l,p⟩
  obtain ⟨i,_,t⟩ := ctx.press read step
  obtain ⟨_,_,ik,_⟩ := t _ b
  exact ⟨i,ik,fun D d => (t D d).imp fun _ a => ⟨a.1,a.2.2⟩⟩

theoremₛ Context.acc_club (ctx : Context Z ω κ θ) (e : Oc_club_d θ E) :
    ∃ D, Oc_club_d θ D ∧ ∀ z, M.mem z D → Oc_acc_d E z := by
  let I := pairs Z
  obtainₛ R, _rel, read := ⟪x, y ∈ θ | y ∈ E ∧ x ∈ y⟫ using I
  obtain ⟨D,d,h⟩ := ctx.top.closure_points read (fun _ m =>
    (e.2 _ m).imp fun y n => ⟨e.1.1 _ n.1,n⟩)
  refine ⟨D,d,?_⟩
  intro z m
  obtain ⟨_,l,k⟩ := h z m
  obtain ⟨x,a⟩ := l.2.1
  obtain ⟨y,g,n,_⟩ := k _ a
  exact ⟨⟨y,g,n⟩,fun _ b => (k _ b).imp fun _ v => ⟨v.1,v.2.2,v.2.1⟩⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
