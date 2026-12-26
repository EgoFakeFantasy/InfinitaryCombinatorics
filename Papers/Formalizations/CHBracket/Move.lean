import Formalizations.CHBracket.Depends

/-!
# Transport of addresses along a partial order embedding

A transport records the actual output and payment equations. It does
not prescribe values of the coordinate embedding outside the set of
dependencies.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

variable [OrderBot Λ] {Γ : Type} [LinearOrder Γ] [OrderBot Γ]
  {S T : Set Λ} {e : Λ → Γ} {p r : Iter Λ} {q t : Iter Γ}

structure Place (S : Set Λ) (e : Λ → Γ) : Prop where
  zero : e ⊥ = ⊥
  lt : ∀ i ∈ S, ∀ j ∈ S, (e i < e j ↔ i < j)

namespace Place

theorem inj (h : Place S e) : InjOn e S := by
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt fun l => ((h.lt _ hj _ hi).mpr l).ne eq.symm)
    (le_of_not_gt fun l => ((h.lt _ hi _ hj).mpr l).ne eq)

theorem le (h : Place S e) {i j} (hi : i ∈ S) (hj : j ∈ S) : e i ≤ e j ↔ i ≤ j :=
  not_lt.symm.trans ((not_congr (h.lt _ hj _ hi)).trans not_lt)

theorem restrict (h : Place S e) (l : T ⊆ S) : Place T e :=
  ⟨h.zero,fun _ a _ b => h.lt _ (l a) _ (l b)⟩

end Place

def Coords (S : Set Λ) (e : Λ → Γ) (x : A Λ) (y : A Γ) : Prop :=
  ∀ i ∈ S, x i = y (e i)

def slots (e : Λ → Γ) (a : Λ × OmegaOne) := (e a.1,a.2)

structure Moves (p : Iter Λ) (q : Iter Γ) (S : Set Λ) (e : Λ → Γ) : Prop where
  src : Controls p S
  into : Place S e
  supp : q.supp = e '' p.supp
  dom : q.dom = slots e '' p.dom
  out : ∀ x y, Coords S e x y → Coords S e (p.f x) (q.f y)
  pay : ∀ x y, Coords S e x y → ∀ i ∈ S, ∀ ν, e (p.pay i ν x).val = (q.pay (e i) ν y).val

namespace Moves

theorem mem_supp (m : Moves p q S e) {i} (hi : i ∈ S) : e i ∈ q.supp ↔ i ∈ p.supp := by
  rw [m.supp,m.into.inj.mem_image_iff m.src.supp hi]

theorem mem_dom (m : Moves p q S e) {i} (hi : i ∈ S) (ν) :
    (e i,ν) ∈ q.dom ↔ (i,ν) ∈ p.dom := by
  rw [m.dom]
  refine ⟨?_,fun h => ⟨(i,ν),h,rfl⟩⟩
  rintro ⟨⟨j,μ⟩,h,eq⟩
  obtain ⟨l,rfl⟩ := Prod.mk.inj eq
  have a : j = i := m.into.inj (m.src.supp (p.active _ h)) hi l
  rwa [← a]

theorem target (m : Moves p q S e) : Controls q (e '' S) where
  zero := ⟨_,m.src.zero,m.into.zero⟩
  supp := m.supp ▸ image_mono m.src.supp
  outputs x y u := by
    rintro _ ⟨i,hi,rfl⟩
    have c : Coords S e (x ∘ e) y := fun _ l => u (mem_image_of_mem _ l)
    exact (m.out (x ∘ e) x (fun _ _ => rfl) _ hi).symm.trans (m.out _ _ c _ hi)
  payments x y u j ν := by
    by_cases a : (j,ν) ∈ q.dom
    · obtain ⟨i,hi,rfl⟩ : j ∈ e '' S := (show q.supp ⊆ e '' S by
        rw [m.supp]; exact image_mono m.src.supp) (q.active _ a)
      have c : Coords S e (x ∘ e) y := fun _ l => u (mem_image_of_mem _ l)
      exact Chip.ext ((m.pay (x ∘ e) x (fun _ _ => rfl) _ hi ν).symm.trans
        (m.pay _ _ c _ hi ν))
    rw [q.unused _ _ a,q.unused _ _ a]
  values j ν y := by
    by_cases a : (j,ν) ∈ q.dom
    · obtain ⟨i,hi,rfl⟩ : j ∈ e '' S := (show q.supp ⊆ e '' S by
        rw [m.supp]; exact image_mono m.src.supp) (q.active _ a)
      exact ⟨_,m.src.values i ν (y ∘ e),m.pay (y ∘ e) y (fun _ _ => rfl) _ hi ν⟩
    rw [q.unused _ _ a]
    exact ⟨_,m.src.zero,m.into.zero⟩

theorem enlarge (m : Moves p q S e) (sub : S ⊆ T) (l : Place T e) : Moves p q T e where
  src := m.src.enlarge sub
  into := l
  supp := m.supp
  dom := m.dom
  out x y u i hi := by
    by_cases a : i ∈ S
    · exact m.out _ _ (fun _ h => u _ (sub h)) _ a
    have k : i ∉ p.supp := fun h => a (m.src.supp h)
    have d : e i ∉ q.supp := by
      rw [m.supp,l.inj.mem_image_iff (m.src.supp.trans sub) hi]
      exact k
    rw [p.fixed _ k,q.fixed _ d,u _ hi]
  pay x y u i hi ν := by
    by_cases a : i ∈ S
    · exact m.pay _ _ (fun _ h => u _ (sub h)) _ a ν
    have k : (i,ν) ∉ p.dom := fun h => a (m.src.supp (p.active _ h))
    have d : (e i,ν) ∉ q.dom := by
      intro h
      have e' := q.active _ h
      rw [m.supp,l.inj.mem_image_iff (m.src.supp.trans sub) hi] at e'
      exact a (m.src.supp e')
    rw [p.unused _ _ k,q.unused _ _ d]
    exact l.zero

theorem unique (m : Moves p q S e) (n : Moves p t S e) : q = t := by
  have eq := m.supp.trans n.supp.symm
  have es := m.dom.trans n.dom.symm
  refine Plan.ext eq ?_ es ?_
  · funext y j
    by_cases a : j ∈ e '' S
    · obtain ⟨i,hi,rfl⟩ := a
      exact (m.out (y ∘ e) y (fun _ _ => rfl) _ hi).symm.trans
        (n.out (y ∘ e) y (fun _ _ => rfl) _ hi)
    rw [q.fixed _ (fun h => a (m.target.supp h)),t.fixed _ (fun h => a (n.target.supp h))]
  funext j ν y
  by_cases a : j ∈ e '' S
  · obtain ⟨i,hi,rfl⟩ := a
    exact Chip.ext ((m.pay (y ∘ e) y (fun _ _ => rfl) _ hi ν).symm.trans
      (n.pay (y ∘ e) y (fun _ _ => rfl) _ hi ν))
  rw [q.unused _ _ (fun h => a (m.target.supp (q.active _ h))),
    t.unused _ _ (fun h => a (n.target.supp (t.active _ h)))]

end Moves

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
