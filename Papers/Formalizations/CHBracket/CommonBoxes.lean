import Formalizations.CHBracket.ClosedLift

/-!
# Comparing two names using one common ground box

Over any fixed ground address, both tail addresses may be specified
independently. A sufficiently small common restriction preserves both
finite tests. In particular the first outputs can always be separated.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable {Γ : Type} [LinearOrder Γ] {D : Λ → Type} [∀ i, Inhabited (D i)]
  {E : Γ → Type} [∀ i, Inhabited (E i)] {s t u : WithTop Γ}

namespace Family
open Plan
variable {n : ℕ} {S T : Finset Γ} {g : Guard Γ} {p q r : Family D E ⊤}
  {w v : Γ → Word n} {k : Γ}

variable [OrderBot Γ] (K : Coordinates Γ)

theorem locate_over (l : q ≤ p) (x y) (n : ℕ) :
    ∃ N ∈ 𝓝 x, ∀ a : Full D, ∀ h : a ≤ q.base, (∀ z, pull h z ∈ N) →
      ∃ t, ∃ u : t ≤ q, t.base = a ∧ ∀ b c,
        Close n (K.view (liftAddr l x y)) (K.view (liftAddr (u.trans l) b c)) := by
  have near : {z | Close n (K.view (liftAddr l x y)) (K.view z)} ∈ 𝓝 (liftAddr l x y) :=
    (K.cont.tendsto _).eventually (Close.nhds _ n)
  obtain ⟨T,m,k⟩ := box near
  let w (i) := clip m (liftAddr l x y i)
  obtain ⟨N,hN,u⟩ := subface l (show Fits T w (liftAddr l x y) from fun _ _ => rfl)
  refine ⟨N,hN,fun a h e => ?_⟩
  obtain ⟨t,le,base,v⟩ := u a h e
  exact ⟨t,le,base,fun b c => k _ (fits_part v b c)⟩

theorem locate_pair {z : Sync D E ⊤} (l : z.left ≤ p) (k : z.right ≤ p) (x y t) (n : ℕ) :
    ∃ u, ∃ sub : u ≤ z,
      (∀ a b, Close n (K.view (liftAddr l x y))
        (K.view (liftAddr ((Sync.left_le sub).trans l) a b))) ∧
      (∀ a b, Close n (K.view (liftAddr k x t))
        (K.view (liftAddr ((Sync.right_le sub).trans k) a b))) := by
  obtain ⟨B,hB,f⟩ := locate_over K l x y n
  obtain ⟨C,hC,g⟩ := locate_over K k x t n
  obtain ⟨U,m,s⟩ := box (inter_mem hB hC)
  let a := z.left.base.part_le U (fun i => clip m (x i))
  have both (v) := s _ (show Fits U (fun i => clip m (x i)) (pull a v) from
    Plan.fits_of_part (le_refl _) v)
  obtain ⟨r,l₁,e₁,t₁⟩ := f _ a (fun v => (both v).1)
  obtain ⟨w,l₂,e₂,t₂⟩ := g _ (a.trans_eq z.same)
    (fun v => by rw [pull_target z.same.symm _ a]; exact (both v).2)
  exact ⟨⟨r,w,e₁.trans e₂.symm⟩,⟨l₁,l₂⟩,t₁,t₂⟩

theorem away (l : q ≤ p) (x : A Λ) (a : X) :
    ∃ y, (K.view (liftAddr l x y)).1 ≠ a := by
  let y : A Γ := fun _ _ => true
  let t : A Γ := fun _ _ => false
  by_cases h : (K.view (liftAddr l x y)).1 = a
  · have diff : Prev ⊥ t y := fun _ l => (not_lt_bot l).elim
    exact ⟨t,fun e => Bool.false_ne_true (congrFun
      (((tri_pull (tail_mono l x)).fiber diff).mp (e.trans h.symm)) 0)⟩
  exact ⟨y,h⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
