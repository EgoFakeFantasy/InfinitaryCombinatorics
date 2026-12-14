import InfinitaryCombinatorics.Forcing.LocalNames
import InfinitaryCombinatorics.Forcing.BaireNames

/-! A relation local in each argument admits small witnesses even
if arbitrary Boolean mixtures make the space of names very large. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal

variable {B : Type} [CompleteBooleanAlgebra B] {p a b c d : B}

def AgreeOn (p a b : B) := p ⊓ a = p ⊓ b

theorem AgreeOn.refl (p a : B) : AgreeOn p a a := rfl

theorem AgreeOn.inf (h : AgreeOn p a b) (k : AgreeOn p c d) : AgreeOn p (a ⊓ c) (b ⊓ d) := by
  unfold AgreeOn at *
  rw [← inf_assoc,h,inf_right_comm, k,inf_right_comm,inf_assoc]

theorem AgreeOn.compl (h : AgreeOn p a b) : AgreeOn p aᶜ bᶜ := by
  unfold AgreeOn at *
  have eq (a : B) : p ⊓ (p ⊓ a)ᶜ = p ⊓ aᶜ := by
    rw [compl_inf,inf_sup_left,inf_compl_eq_bot,bot_sup_eq]
  rw [← eq a, h, eq]

theorem AgreeOn.join {I : Sort*} {f g : I → B} (h : ∀ i, AgreeOn p (f i) (g i)) :
    AgreeOn p (⨆ i, f i) (⨆ i, g i) := by
  unfold AgreeOn at *
  rw [inf_iSup_eq,inf_iSup_eq]
  exact iSup_congr h

theorem AgreeOn.meet {I : Sort*} {f g : I → B} (h : ∀ i, AgreeOn p (f i) (g i)) :
    AgreeOn p (⨅ i, f i) (⨅ i, g i) := by
  have l {u v : I → B} (e : ∀ i, p ⊓ u i = p ⊓ v i) : p ⊓ (⨅ i, u i) ≤ p ⊓ (⨅ i, v i) :=
    le_inf inf_le_left (le_iInf fun i => (inf_le_inf_left _ (iInf_le _ i)).trans
      ((e i).le.trans inf_le_right))
  exact le_antisymm (l (u := f) (v := g) h) (l (u := g) (v := f) fun i => Eq.symm (h i))

variable {X Y I J P : Type} [Preorder P] {D : X → Prop} {E : Y → Prop}
  {enc : X → I → Completion P} {dec : Y → J → Completion P} {R : X → Y → Completion P}

theorem local_values (hx : LocalCover enc D ℵ₁) (hy : LocalCover dec E ℵ₁)
    (locality : ∀ p : P, ∀ x x' y y',
      (∀ i, AgreeOn (cone p) (enc x i) (enc x' i)) →
      (∀ j, AgreeOn (cone p) (dec y j) (dec y' j)) →
      AgreeOn (cone p) (R x y) (R x' y'))
    (bound : ∀ K : Type, #K < ℵ₁ → ∀ f : K → X, (∀ i, D (f i)) →
      ∃ y, E y ∧ ∀ i, R (f i) y = ⊤)
    (escape : ∀ K : Type, #K < ℵ₁ → ∀ f : K → Y, (∀ i, E (f i)) →
      ∃ x, D x ∧ ∀ i, R x (f i) = ⊥) :
    BoundingValue D E R ℵ₁ ∧ DominatingValue D E R ℵ₁ := by
  obtain ⟨F,size,valid,cover⟩ := hx
  obtain ⟨G,sz,ok,rep⟩ := hy
  have one : #ℕ < ℵ₁ := mk_nat.trans_lt aleph0_lt_aleph_one
  refine ⟨⟨⟨F,size,valid,?_⟩,bound⟩,⟨⟨G,sz,ok,?_⟩,escape⟩⟩
  · intro y ey
    obtain ⟨x,dx,bad⟩ := escape _ one (fun _ => y) (fun _ => ey)
    refine cone_dense.detect ?_
    rintro _ ⟨p,rfl⟩ l
    obtain ⟨q,qp,z,hz,h⟩ := cover x dx p
    have eq := locality q x z y y h (fun _ => rfl)
    have low := (cone_mono qp).trans (l.trans ((iInf_le _ z).trans (iInf_le _ hz)))
    unfold AgreeOn at eq
    rw [bad 0,inf_bot_eq,inf_eq_left.mpr low] at eq
    exact cone_pos q eq.symm
  intro x dx
  obtain ⟨y,ey,hit⟩ := bound _ one (fun _ => x) (fun _ => dx)
  apply top_unique
  apply Heyting.Regular.coe_le_coe.mp
  intro p _
  apply cone_le.mp
  refine cone_le_of_dense fun r _ => ?_
  obtain ⟨q,qr,z,hz,h⟩ := rep y ey r
  have eq := locality q x x y z (fun _ => rfl) h
  unfold AgreeOn at eq
  rw [hit 0,inf_top_eq] at eq
  exact ⟨q,qr,le_iSup_of_le z (le_iSup_of_le hz (eq.le.trans inf_le_right))⟩

end InfinitaryCombinatorics.Forcing
