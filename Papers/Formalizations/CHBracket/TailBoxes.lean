import Formalizations.CHBracket.Signals

/-!
# Refining a tail box above a smaller ground box

An open test on a pair of addresses can be made uniform by a
restriction of the ground parameter and of finitely many tail bits.
The tail restriction may be padded by any prescribed finite set.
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

theorem box_at (p : Family D E ⊤) {x : A Λ} {y : A Γ}
    {R : A Λ × A Γ → Prop} (h : ∀ᶠ z in 𝓝 (x,y), R z) :
    ∃ q, ∃ l : q ≤ p, ∀ a b, R (pull (base_mono l) a,liftAddr l a b) := by
  obtain ⟨B,hB,C,hC,t⟩ := mem_nhds_prod_iff.mp (show {z | R z} ∈ 𝓝 (x,y) from h)
  obtain ⟨U,m,hU⟩ := box hB
  obtain ⟨S,n,hS⟩ := box hC
  let a := p.base.part_le U (fun i => clip m (x i))
  let b := (p.rebase a).part_le S (fun i => clip n (y i))
  have l := b.trans (rebase_le a)
  refine ⟨_,l,fun u v => t ?_⟩
  refine ⟨hU _ (Plan.fits_of_part (le_refl _) u),hS _ ?_⟩
  rw [lift_comp b (rebase_le a),lift_rebase]
  have e : liftAddr b u v = tag S (fun i => clip n (y i)) v := lift_same b rfl _ _ _ rfl
  simp only [e]
  exact tag_fits _ _ _

theorem tail_predense (l : q ≤ p) (S : Finset Γ) (n : ℕ) :
    ∃ r ≤ q, ∃ u : Γ → Word n, r ≤ p.part S u := by
  let x : A Λ := default
  let y : A Γ := default
  let u (i : Γ) := clip n (liftAddr l x y i)
  obtain ⟨N,hN,h⟩ := subface l (show Fits S u (liftAddr l x y) from fun _ _ => rfl)
  obtain ⟨T,m,k⟩ := box hN
  let a := q.base.part_le T (fun i => clip m (x i))
  obtain ⟨r,e,_,b⟩ := h _ a fun z => k _ (Plan.fits_of_part (le_refl _) _)
  exact ⟨r,e,u,b⟩

theorem separated {i : Γ} (hi : i ∈ S) (ne : w i ≠ v i) :
    cone (p.part S w) ⊓ cone (p.part S v) = ⊥ := by
  by_contra e
  obtain ⟨r,l,k⟩ := cone_compat.mp e
  let x : A Λ := default
  exact Plan.separate hi ne ⟨r.tail x,tail_mono l x,tail_mono k x⟩

theorem face_cover (p : Family D E ⊤) (S : Finset Γ) (k : ℕ) :
    cone p ≤ ⨆ a : Assignment S k, cone (p.face S a) := by
  refine cone_le_iSup_iff.mpr fun q l => ?_
  obtain ⟨r,sub,u,h⟩ := tail_predense l S k
  exact ⟨r,sub,stamp S u,by rw [face_stamp]; exact cone_mono h⟩

theorem fits_part (l : q ≤ p.part S w) (x y) :
    Fits S w (liftAddr (l.trans (p.part_le S w)) x y) :=
  Plan.fits_of_part (p := p.tail (pull (base_mono l) x)) (tail_mono l x) y

theorem locate [OrderBot Γ] (K : Coordinates Γ) (l : q ≤ p) (x y) (n : ℕ) :
    ∃ r, ∃ u : r ≤ q, ∀ a b,
      Close n (K.view (liftAddr l x y)) (K.view (liftAddr (u.trans l) a b)) := by
  obtain ⟨r,u,h⟩ := box_at q (((K.cont.comp (lift_cont l)).tendsto (x,y)).eventually
    (Close.nhds _ n))
  exact ⟨r,u,fun a b => by rw [lift_comp u l]; exact h a b⟩

end Family

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
