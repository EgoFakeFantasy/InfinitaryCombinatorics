import InfinitaryCombinatorics.PCF.FiniteSlotMenu

/-!
# A single source graph and a single cut schedule realize all disjoint slots
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ μ τ : Cardinal.{u}} {k : Point δ → Cardinal.{u}}
  {C E : Set (Point δ)} {V : Ideal (Point δ)} {G : Cardinal.{u} → Set (Point δ × ℕ)}
  {d a n : ℕ} {P : Point δ → Set (Ideal (Point δ))} {K : Ideal (CutFiber P)}
  {x : CutFiber P} {m : CutFiber P → ℕ}
  {D : Set (Point δ)} {p : CutFiber P → ℕ → AddressBook δ}
  {p' : CutFiber (HighContact k E a) → ℕ → AddressBook δ}

  {T S : Set (Point δ)} {j : Point δ} {r b : ℕ} {X : Type u} {L : Ideal X}
  {z : X → Point δ × ℕ} {f : Point δ → ℕ} {ρ : Cardinal.{u}}

theorem SlotMenu.schedule (u : SlotMenu G μ E a)
    (R : X → ℕ → Prop) (h : ∀ x b c, R x b → R x c → b = c) :
    ∃ s : X → ℕ, (∀ x, a ≤ s x) ∧ ∀ x b, R x b → s x = u.row b := by
  classical
  let s (x : X) := if h : ∃ b, R x b then u.row h.choose else a
  refine ⟨s,?_,?_⟩
  · intro x
    unfold s
    split
    · exact u.late _
    exact le_rfl
  intro x b hb
  have hx : ∃ c, R x c := ⟨b,hb⟩
  unfold s
  rw [dif_pos hx,h x _ b hx.choose_spec hb]

theorem SlotMenu.aligned (u : SlotMenu G μ E a) (w : ClubReservoir E P) :
    ∃ (f : Point δ → ℕ) (m : CutFiber P → ℕ), (∀ j, a ≤ f j) ∧ (∀ x, a ≤ m x) ∧
      (∀ j b, j ∈ u.sites b → f j = u.row b) ∧
      ∀ x b, x.law.Eventually (u.sites b) → m x = u.row b := by
  obtain ⟨f,hf,he⟩ := u.schedule (fun j b => j ∈ u.sites b) u.apart
  have hd (x : CutFiber P) (b c : ℕ) (hb : x.law.Eventually (u.sites b))
      (hc : x.law.Eventually (u.sites c)) : b = c := by
    by_contra hn
    exact (x.cut w.toClubPressure).ultra.1.not_eventually_of_forall_not
      (fun j hj => hn (u.apart j b c hj.1 hj.2)) (x.law.eventually_and hb hc)
  obtain ⟨m,hm,hg⟩ := u.schedule _ hd
  exact ⟨f,m,hf,hm,he,hg⟩

end InfinitaryCombinatorics.PCF
