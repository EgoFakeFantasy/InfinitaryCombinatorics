import Formalizations.MeetingMADBoundary.Nwd
import Formalizations.MeetingMAD.UniformReceiver
import Mathlib.Topology.Baire.Lemmas

namespace Formalizations.MeetingMADBoundary

open Set InfinitaryCombinatorics InfinitaryCombinatorics.SetIdeal
open InfinitaryCombinatorics.Forcing Sacks
open Formalizations.MeetingMAD

/-- The square source has actual Cantor finite Bolzano-Weierstrass,
using ordinary finite errors and the genuine positive diagonal. -/
theorem square_cantor_finBW (c : SquarePoint → Sacks.Space) :
    ∃ T : Set SquarePoint, squareIdeal.Positive T ∧ ∃ x : Sacks.Space,
      ∀ n, (T \ {p | PiNat.res (c p) n = PiNat.res x n}).Finite := by
  classical
  let Pos := {A : Set SquarePoint // squareIdeal.Positive A}
  have hex (n : ℕ) (A : Pos) : ∃ b : Bool, squareIdeal.Positive (A.val ∩ {p | c p n = b}) := by
    by_contra! h
    have h0 : squareIdeal.Small (· ∈ A.val ∩ {p | c p n = false}) := not_not.mp (h false)
    have h1 : squareIdeal.Small (· ∈ A.val ∩ {p | c p n = true}) := not_not.mp (h true)
    apply A.property
    apply squareIdeal.subset_small (squareIdeal.union_small h0 h1)
    intro p hp
    cases he : c p n
    · exact Or.inl ⟨hp,he⟩
    · exact Or.inr ⟨hp,he⟩
  choose b hb using hex
  let next (n : ℕ) (A : Pos) : Pos := ⟨A.val ∩ {p | c p n = b n A},hb n A⟩
  let chain : ℕ → Pos := Nat.rec ⟨univ,squareIdeal_proper⟩ next
  let Q : ℕ → Set SquarePoint := fun n => (chain n).val
  let x : Sacks.Space := fun n => b n (chain n)
  have hs (n : ℕ) : Q (n+1) = Q n ∩ {p | c p n = x n} := rfl
  have anti : Antitone Q := antitone_nat_of_succ_le (fun n => by rw [hs]; exact inter_subset_left)
  have hmatch (n : ℕ) : Q n ⊆ {p | PiNat.res (c p) n = PiNat.res x n} := by
    induction n with
    | zero => simp [PiNat.res]
    | succ n ih =>
      intro p hp
      rw [hs] at hp
      have he := ih hp.1
      change PiNat.res (c p) (n+1) = PiNat.res x (n+1)
      rw [PiNat.res_succ,PiNat.res_succ,he]
      exact congrArg (fun z => z :: PiNat.res x n) hp.2
  obtain ⟨T,_,hpos,hsub⟩ := actual_square_positive_diagonal Q (fun n => (chain n).property)
    (fun i j hij => Set.Finite.subset Set.finite_empty (fun p h => (h.2 (anti hij h.1)).elim))
  exact ⟨T,hpos,x,fun n => (hsub n).subset (fun p hp => ⟨hp.1,fun h => hp.2 (hmatch n h)⟩)⟩

/-- Any actual square map into a target raw transports finite
Bolzano-Weierstrass with ordinary finite errors, in the direction of
the Katětov order relevant here. -/
theorem cantor_finBW_via_square_map {Z : Type} (J : SetIdeal Z) (Q : Set Z)
    (f : SquarePoint → Z) (hrange : ∀ p, f p ∈ Q)
    (hsmall : ∀ U : Set Z, J.Small (· ∈ U) → squareIdeal.Small (· ∈ f ⁻¹' U))
    (c : Z → Sacks.Space) : ∃ T ⊆ Q, J.Positive T ∧ ∃ x : Sacks.Space,
      ∀ n, (T \ {z | PiNat.res (c z) n = PiNat.res x n}).Finite := by
  obtain ⟨T,hT,x,hconv⟩ := square_cantor_finBW (c ∘ f)
  refine ⟨f '' T,by rintro _ ⟨p,_,rfl⟩; exact hrange p,?_,x,fun n => ?_⟩
  · intro hbad
    exact hT (squareIdeal.subset_small (hsmall _ hbad) (fun p hp => ⟨p,hp,rfl⟩))
  · apply ((hconv n).image f).subset
    rintro _ ⟨⟨p,hp,rfl⟩,hn⟩
    exact ⟨p,⟨hp,hn⟩,rfl⟩

theorem square_downcone_finBW {Z : Type} (J : SetIdeal Z) (hJ : Katetov J squareIdeal)
    (c : Z → Sacks.Space) : ∃ T : Set Z, J.Positive T ∧ ∃ x : Sacks.Space,
      ∀ n, (T \ {z | PiNat.res (c z) n = PiNat.res x n}).Finite := by
  obtain ⟨f,hf⟩ := hJ
  obtain ⟨T,_,hT,x,hconv⟩ := cantor_finBW_via_square_map J univ f (fun _ => mem_univ _) hf c
  exact ⟨T,hT,x,hconv⟩

theorem square_uniform_source_hereditary_finBW {Z : Type} {J : SetIdeal Z}
    (S : SquareUniformSource J) (Q : Set Z) (hQ : J.Positive Q) (c : Z → Sacks.Space) :
    ∃ T ⊆ Q, J.Positive T ∧ ∃ x : Sacks.Space,
      ∀ n, (T \ {z | PiNat.res (c z) n = PiNat.res x n}).Finite := by
  obtain ⟨f,hf,hs⟩ := S.hereditaryMap Q hQ
  exact cantor_finBW_via_square_map J Q f hf hs c

/-- A countable set of Cantor reals converging modulo finite to a single
point is literally nowhere dense. -/
theorem countable_convergent_nowhereDense (A : Set Sacks.Space) (hA : A.Countable) (x : Sacks.Space)
    (h : ∀ n, (A \ patch (PiNat.res x n)).Finite) : IsNowhereDense A := by
  classical
  have hcl : closure A ⊆ insert x A := by
    intro y hy
    by_cases he : y = x
    · exact Or.inl he
    by_cases hmem : y ∈ A
    · exact Or.inr hmem
    exfalso
    have hdiff : ∃ n, y n ≠ x n := by
      by_contra! hn
      exact he (funext hn)
    obtain ⟨n,hn⟩ := hdiff
    let V := patch (PiNat.res x (n+1))
    have hyV : y ∉ V := by
      intro hyV
      have heq : PiNat.res y (PiNat.res x (n+1)).length = PiNat.res x (n+1) := hyV
      rw [PiNat.res_length] at heq
      exact hn (PiNat.res_eq_res.mp heq (show n < n+1 by omega))
    let B := A \ V
    have hB : B.Finite := h (n+1)
    have ho : IsOpen (Vᶜ \ B) := (Cohen.patch_clopen _).1.isOpen_compl.sdiff hB.isClosed
    have hyW : y ∈ Vᶜ \ B := ⟨hyV,fun h => hmem h.1⟩
    obtain ⟨z,hz,hza⟩ := mem_closure_iff.mp hy _ ho hyW
    exact hz.2 ⟨hza,hz.1⟩
  have hc : (closure A).Countable := (hA.insert x).mono hcl
  change interior (closure A) = ∅
  have he : (⋃ y ∈ closure A, ({y} : Set Sacks.Space)) = closure A := by
    ext y
    simp
  rw [← he]
  exact interior_biUnion_of_isClosed (fun _ _ => isClosed_singleton) hc
    (fun y _ => cantor_singleton_nowhere_dense y)

/-- The actual countable dense nowhere-dense ideal is outside the whole
square Katětov down-cone. This is a method boundary, not a model with
no Cohen-indestructible MAD. -/
theorem nodeNwd_not_katetov_square : ¬Katetov nodeNwd squareIdeal := by
  rintro ⟨f,hf⟩
  let c : SquarePoint → Sacks.Space := nodeCode ∘ f
  obtain ⟨T,hT,x,hconv⟩ := square_cantor_finBW c
  let U := f '' T
  let A := nodeCode '' U
  have hA : A.Countable := (Set.to_countable U).image _
  have hfinite (n : ℕ) : (A \ patch (PiNat.res x n)).Finite := by
    apply ((hconv n).image c).subset
    rintro z ⟨⟨u,⟨p,hp,rfl⟩,rfl⟩,hn⟩
    refine ⟨p,⟨hp,fun h => hn ?_⟩,rfl⟩
    change PiNat.res (nodeCode (f p)) (PiNat.res x n).length = PiNat.res x n
    rw [PiNat.res_length]
    exact h
  have hsmall : nodeNwd.Small (· ∈ U) := countable_convergent_nowhereDense A hA x hfinite
  exact hT (squareIdeal.subset_small (hf U hsmall) (fun p hp => ⟨p,hp,rfl⟩))

end Formalizations.MeetingMADBoundary