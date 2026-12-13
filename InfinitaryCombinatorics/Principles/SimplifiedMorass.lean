import InfinitaryCombinatorics.Principles.MorassMaps

/-! The extra size and splitting conditions for a neat simplified
(κ,1)-morass. P2 and P5 are in MorassDiagram. The mixed-source P4
follows from the equal-source version. -/
namespace InfinitaryCombinatorics.MorassDiagram
open Set Cardinal
universe u
variable {X Y : Type u} [LinearOrder X] [LinearOrder Y] (M : MorassDiagram X Y)

/-- Count distinct restrictions, ignoring arbitrary values off the source. -/
def restrictions (i j : X) : Set (M.L i → Y) :=
  (fun f : Y → Y => fun z : M.L i => f z.val) '' M.F i j

theorem mixed_aux {i j k : X} {f g} (hij : i < j) (hjk : j < k)
    (hk : ¬ ∃ a, LastBefore a k) (hf : f ∈ M.F i k) (hg : g ∈ M.F j k) :
    ∃ r, i < r ∧ j < r ∧ r < k ∧ ∃ h ∈ M.F r k, ∃ p ∈ M.F i r, ∃ q ∈ M.F j r,
      EqOn f (h ∘ p) (M.L i) ∧ EqOn g (h ∘ q) (M.L j) := by
  obtain ⟨a, ha, b, hb, ef⟩ := M.factor hij hjk hf
  obtain ⟨r, hjr, hrk, h, hh, u, hu, q, hq, eb, eg⟩ := M.directed hjk hk hb hg
  obtain ⟨p, hp, ep⟩ := M.compose hij hjr ha hu
  refine ⟨r, hij.trans hjr, hjr, hrk, h, hh, p, hp, q, hq, ?_, eg⟩
  intro z hz
  exact (ef hz).trans ((eb (M.maps ha hz)).trans (congrArg h (ep hz).symm))

theorem mixed {i j k : X} {f g} (hik : i < k) (hjk : j < k)
    (hk : ¬ ∃ a, LastBefore a k) (hf : f ∈ M.F i k) (hg : g ∈ M.F j k) :
    ∃ r, i < r ∧ j < r ∧ r < k ∧ ∃ h ∈ M.F r k, ∃ p ∈ M.F i r, ∃ q ∈ M.F j r,
      EqOn f (h ∘ p) (M.L i) ∧ EqOn g (h ∘ q) (M.L j) := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact M.mixed_aux h hjk hk hf hg
  · obtain ⟨r,hr,hrs,t⟩ := M.directed hik hk hf hg
    exact ⟨r,hr,hr,hrs,t⟩
  · obtain ⟨r,hjr,hir,hrk,u,hu,p,hp,q,hq,eg,ef⟩ := M.mixed_aux h hik hk hg hf
    exact ⟨r,hir,hjr,hrk,u,hu,q,hq,p,hp,ef,eg⟩

variable [WellFoundedLT X]

/-- Any finite support at a limit is covered by a single earlier map. -/
theorem finite_cover {i j : X} (hij : i < j) (hj : ¬ ∃ k, LastBefore k j)
    (hne : (M.L j).Nonempty) {s : Set Y} (hs : s.Finite) (hsub : s ⊆ M.L j) :
    ∃ k, i < k ∧ k < j ∧ ∃ f ∈ M.F k j, s ⊆ f '' M.L k := by
  induction s, hs using Set.Finite.induction_on with
  | empty =>
    obtain ⟨y,hy⟩ := hne
    obtain ⟨_,_,_,f,hf,_⟩ := M.ancestor hij hy
    obtain ⟨k,hik,hkj,g,hg,_⟩ := M.directed hij hj hf hf
    exact ⟨k,hik,hkj,g,hg,empty_subset _⟩
  | @insert y s _ _ ih =>
    obtain ⟨k,hik,hkj,f,hf,hfs⟩ := ih (fun _ h => hsub (mem_insert_of_mem _ h))
    obtain ⟨x,_,hx,g,hg,eg⟩ := M.ancestor hkj (hsub (mem_insert _ _))
    obtain ⟨r,hkr,hrj,u,hu,p,hp,q,hq,ef,eq⟩ := M.directed hkj hj hf hg
    refine ⟨r,hik.trans hkr,hrj,u,hu,insert_subset ?_ ?_⟩
    · exact ⟨q x,M.maps hq hx,(eq hx).symm.trans eg⟩
    · intro z hz
      obtain ⟨v,hv,ev⟩ := hfs hz
      exact ⟨p v,M.maps hp hv,(ef hv).symm.trans ev⟩

variable [OrderBot X] [OrderTop X] [WellFoundedLT Y]

/-- Levels have the specified order types, with dimensions measured
on the original small types. The top is the successor cardinal. -/
structure Simplified (κ : Cardinal.{u}) : Prop where
  regular : κ.IsRegular
  uncountable : ℵ₀ < κ
  height : Ordinal.type (fun i j : Iio (⊤ : X) => i < j) = κ.ord
  initial : M.Initial
  root : ∃ y, M.L ⊥ = {y}
  terminal : Ordinal.type (fun x y : M.L ⊤ => x < y) = (Order.succ κ).ord
  narrow : ∀ i < ⊤, (M.L i).Nonempty ∧ #(M.L i) < κ
  small : ∀ i j, i < j → j < ⊤ → #(M.restrictions i j) < κ
  split : ∀ i j, LastBefore i j →
    (∃ f ∈ M.F i j, EqOn f id (M.L i)) ∧
    ∃ s ∈ M.F i j, ∃ d ∈ M.L i, EqOn s id (Iio d) ∧ s d ∉ M.L i

variable {M} {κ : Cardinal.{u}}

theorem Simplified.limit (h : M.Simplified κ) : ¬ ∃ k, LastBefore k (⊤ : X) := by
  rintro ⟨k,hk⟩
  letI : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder h.regular.aleph0_le
  obtain ⟨e⟩ := Ordinal.type_eq.mp (h.height.trans (Ordinal.type_toType _).symm)
  obtain ⟨z,hz⟩ := exists_gt (e ⟨k,hk.1⟩)
  obtain ⟨w,rfl⟩ := e.surjective z
  exact (hk.2 w.val w.property).not_gt (e.map_rel_iff.mp hz)

theorem Simplified.kurepa (h : M.Simplified κ) : (M.tree ⊤).Kurepa := by
  have hi : #(Iio (⊤ : X)) = κ := (congrArg Ordinal.card h.height).trans (card_ord _)
  have ht : #(M.L ⊤) = Order.succ κ := (congrArg Ordinal.card h.terminal).trans (card_ord _)
  obtain ⟨e⟩ := Ordinal.type_eq.mp (h.height.trans (Ordinal.type_toType _).symm)
  let z := e.symm (Ordinal.ToType.mk ⟨0,h.regular.ord_pos⟩)
  have hn : (Iio (⊤ : X)).Nonempty := ⟨z.val,z.property⟩
  apply M.kurepa hn h.limit
  · rw [hi]
    exact h.narrow
  · rw [hi,ht]
    exact Order.lt_succ _

end InfinitaryCombinatorics.MorassDiagram
