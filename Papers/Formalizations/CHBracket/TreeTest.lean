import Formalizations.CHBracket.TreeFibre

/-!
# The node test for a continuous family of perfect sets

Compactness makes existence of a branch in a fixed cylinder a
closed condition on the earlier addresses. Following a single
witness shows that the same condition is open.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
open Set Filter Topology Forcing
open scoped Classical
noncomputable section
variable {Λ : Type} [LinearOrder Λ]
open Cardinal

namespace Trees

variable {D : Λ → Type} [∀ i, Inhabited (D i)] {s : WithTop Λ}
  {H : Type} [Preorder H] {G : Segment D s H} {p : Step H} {q : H}

namespace Fibre
variable (F : Fibre s)

def test (u : WordCode) (x : A Λ) := ∃ z, Has u (F.f x z)

theorem cont_left (z : X) : Continuous (fun x => F.f x z) :=
  F.cont.comp (continuous_id.prodMk continuous_const)

theorem cont_right (x : A Λ) : Continuous (F.f x) :=
  F.cont.comp (continuous_const.prodMk continuous_id)

theorem closed (u : WordCode) : IsClosed {x | F.test u x} := by
  let K := {a : A Λ × X | Has u (F.f a.1 a.2)}
  have c : IsClosed K := isClosed_eq (f := fun a : A Λ × X => clip u.1 (F.f a.1 a.2))
    (continuous_pi fun j => (continuous_apply j.val).comp F.cont) continuous_const
  have e : {x | F.test u x} = Prod.fst '' K := by
    ext x
    exact ⟨fun ⟨z,h⟩ => ⟨(x,z),h,rfl⟩,fun ⟨⟨y,z⟩,h,e⟩ => e ▸ (show F.test u y from ⟨z,h⟩)⟩
  rw [e]
  exact (c.isCompact.image continuous_fst).isClosed

theorem flat (u : WordCode) : Flat (F.test u) := by
  intro x
  by_cases h : F.test u x
  · obtain ⟨z,l⟩ := h
    exact ((clip_flat u.1).comp (F.cont_left z) x).mono fun y e =>
      propext ⟨fun _ => ⟨z,l⟩,fun _ => ⟨z,e.trans l⟩⟩
  exact eventually_of_mem ((F.closed u).isOpen_compl.mem_nhds h) fun _ hy =>
    propext (iff_of_false hy h)

theorem depends (u : WordCode) : EarlyAt s (F.test u) := by
  intro x y h
  unfold test
  rw [F.early x y h]

theorem branches (x : A Λ) (z : X) (h : ∀ n, F.test (node z n) x) :
    z ∈ range (F.f x) := by
  by_contra k
  have c := (isCompact_range (F.cont_right x)).isClosed
  obtain ⟨n,l⟩ := Agree.inside (c.isOpen_compl.mem_nhds k)
  obtain ⟨w,e⟩ := h n
  exact l _ (has_agree (has_node z n) e) (mem_range_self w)

theorem perfect {u : WordCode} {x : A Λ} (h : F.test u x) :
    ∃ d : Split u, F.test (d.child false) x ∧ F.test (d.child true) x := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,k,e⟩ := Agree.two z u.1
  have hw : Has u (F.f x w) := (F.lip _ k).clip_eq.symm.trans hz
  obtain ⟨d,a,b⟩ := split_at hz hw ((F.inj _).ne e)
  exact ⟨d,⟨z,a⟩,⟨w,b⟩⟩

end Fibre

end Trees

end
end InfinitaryCombinatorics.Formalizations.CHBracket.Cubical
