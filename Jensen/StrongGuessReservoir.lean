import StrongGuessClubRun

/-! # A single trimming club for each piece

A reservoir can meet every club in a cofinal rich set. Successive
exclusions upgrade this to inclusion of the entire trimmed row in
the target club. The trimming club does not depend on the target.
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


open InfinitaryCombinatorics.Jensen.Morass (Few_d)

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Reservoir_d / reservoirGuess_m (κ θ F H i) in M using I :=
  ⟪∀ E, Oc_club_d(θ,E) → ∃ z C A, rd_entry0_sat_l(z,i,H) ∧
    rd_entry0_sat_l(z,C,F) ∧ Few_d(κ,C) ∧ (∀ x, x ∈ A ↔ x ∈ C ∧ x ∈ E) ∧
    Oc_acc_d(A,z) ∧ Rich_d(κ,i,z,A)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Pass_d / passGuess_m (κ F H i D E) in M using I :=
  ⟪∃ z C A, rd_entry0_sat_l(z,i,H) ∧ rd_entry0_sat_l(z,C,F) ∧
    (∀ x, x ∈ A ↔ x ∈ C ∧ x ∈ D) ∧ A ⊆ E ∧ Oc_acc_d(A,z) ∧ Rich_d(κ,i,z,A)⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Avoid_d / avoidGuess_m (κ θ F H i D E) in M using I :=
  ⟪Oc_club_d(θ,E) ∧ (Oc_club_d(θ,D) → ¬ Pass_d(κ,F,H,i,D,E))⟫

variable (I : kpair_convention_l.Interpretation M) in
set_predicate CaptureBy_d / captureByGuess_m (κ θ F H i D) in M using I :=
  ⟪Oc_club_d(θ,D) ∧ (Reservoir_d(κ,θ,F,H,i) →
    ∀ E, Oc_club_d(θ,E) → Pass_d(κ,F,H,i,D,E))⟫

theoremₛ capture_by (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F) (H i : M.Domain) :
    ∃ D, CaptureBy_d (pairs Z) κ θ F H i D := by
  let I := pairs Z
  by_cases ready : Reservoir_d I κ θ F H i
  · apply Classical.byContradiction
    intro no
    obtainₛ U, pow := ⟪𝒫(θ)⟫
    let φ : BinarySchema 5 := {code := closedₛ avoidGuess_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
    let ρ : Env M 5 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push θ |>.push F |>.push H |>.push i
    have read D E : φ.denote ρ D E ↔ Avoid_d I κ θ F H i D E := readₛ avoidGuess_sat_l I Z.1 ..
    have total (D) (_ : M.mem D U) : ∃ E, φ.denote ρ D E := by
      by_cases d : Oc_club_d θ D
      · apply Classical.byContradiction
        intro n
        exact no ⟨D,d,fun _ E e => Classical.byContradiction fun t =>
          n ⟨E,(read _ _).mpr ⟨e,fun _ => t⟩⟩⟩
      exact ⟨θ,(read _ _).mpr ⟨oc_self_club_l ctx.top.lim,fun a => (d a).elim⟩⟩
    obtain ⟨_,G,g,avoid⟩ := ZFC.collect_choice_l I ctx.choice φ ρ U total
    obtain ⟨E,e,hit⟩ := club_run ctx pow g (fun D B a => ((read _ _).mp (avoid D B a)).1)
    obtain ⟨z,C,A,u,f,small,t,a,r⟩ := ready E e
    obtain ⟨D,B,d,m,sub,p⟩ := hit C small
    obtainₛ V, v := ⟪x ∈ C | x ∈ D⟫
    have av : M.MemberSubset A V := fun x k =>
      (v x).mpr ⟨((t _).mp k).1,sub _ ((t _).mp k).2⟩
    have vc : M.MemberSubset V C := fun x k => ((v x).mp k).1
    exact ((read _ _).mp (avoid _ _ m)).2 d ⟨z,C,V,u,f,v,
      fun x k => p x (vc x k) ((v _).mp k).2,acc_mono av a,
      r.mono (rows.ord f) av (fun _ k => (rows.club f).1.1 _ (vc _ k)) (small.sub vc)⟩
  exact ⟨θ,oc_self_club_l ctx.top.lim,fun a => (ready a).elim⟩

theoremₛ choose_clubs (ctx : Context Z ω κ θ) (rows : Rows Z κ θ S F) (H : M.Domain) :
    ∃ W G, M.IsSetFunctionFromTo (pairs Z) G κ W ∧
      ∀ i D, Rd_entry_d i D G → CaptureBy_d (pairs Z) κ θ F H i D := by
  let I := pairs Z
  let φ : BinarySchema 4 := {code := closedₛ captureByGuess_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest}
  let ρ : Env M 4 := (⟨fun _ => κ,fun _ => κ⟩ : Env M 1) |>.push θ |>.push F |>.push H
  have read i D : φ.denote ρ i D ↔ CaptureBy_d I κ θ F H i D := readₛ captureByGuess_sat_l I Z.1 ..
  obtain ⟨W,G,f,a⟩ := ZFC.collect_choice_l I ctx.choice φ ρ κ (fun i _ =>
    (capture_by ctx rows H i).imp fun D h => (read i D).mpr h)
  exact ⟨W,G,f,fun i D e => (read _ _).mp (a i D e)⟩

end InfinitaryCombinatorics.Jensen.StrongGuessing
