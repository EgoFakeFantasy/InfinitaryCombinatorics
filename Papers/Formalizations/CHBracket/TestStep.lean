import Formalizations.CHBracket.Graph
import Mathlib.Combinatorics.Hall.Finite

/-!
# Finite clopen tests from localizations

At a level n, a list of at most n+1 possible longer levels is given.
Above every occupied word we need 2(n+1) distinct extensions. Hall's
theorem then provides two differently coloured witnesses for each list
member. This is uniform over the actual tree selected by the name.
-/

namespace InfinitaryCombinatorics.Formalizations.CHBracket.TestStep
open Set Forcing
open scoped Classical
noncomputable section

theorem clip_cont (n : ℕ) : Continuous (clip n) := continuous_pi fun i => continuous_apply i.val

theorem cylinder_closed (z : X) (n : ℕ) : IsClosed (PiNat.cylinder z n) := by
  have eq : PiNat.cylinder z n = {w | clip n w = clip n z} :=
    Set.ext fun _ => ⟨fun h => (Agree.of_cylinder h).symm.clip_eq,
      fun h => (Agree.of_clip (Eq.symm h)).cylinder⟩
  rw [eq]
  exact isClosed_eq (clip_cont n) continuous_const

theorem restrict (T : Sacks.Poset) {z : X} (hz : z ∈ T.val) (n : ℕ) :
    ∃ S : Sacks.Poset, S ≤ T ∧ ∀ w ∈ S.val, Agree n z w := by
  have h := T.property.1.closure_nhds_inter z hz (PiNat.self_mem_cylinder z n)
    (PiNat.isOpen_cylinder _ z n)
  rw [((cylinder_closed z n).inter T.property.1.isClosed).closure_eq] at h
  exact ⟨⟨_,h⟩,inter_subset_right,fun _ hw => Agree.of_cylinder hw.1⟩

/-- A finite injective array of paths separates at a common finite level. -/
theorem distinguish {A : Type} [Finite A] (f : A → X) (hf : Function.Injective f) :
    ∃ m, ∀ l ≥ m, Function.Injective (fun a => clip l (f a)) := by
  have ex (p : A × A) : ∃ k, p.1 ≠ p.2 → f p.1 k ≠ f p.2 k := by
    by_cases h : p.1 = p.2
    · exact ⟨0,fun he => (he h).elim⟩
    obtain ⟨k,hk⟩ := Function.ne_iff.mp (hf.ne h)
    exact ⟨k,fun _ => hk⟩
  choose k hk using ex
  obtain ⟨m,hm⟩ := Finite.exists_le k
  refine ⟨m+1,fun l le a b eq => ?_⟩
  by_contra ne
  exact hk (a,b) ne (Agree.of_clip eq _ ((Nat.lt_succ_of_le (hm (a,b))).trans_le le))

def level (T : Sacks.Poset) (m : ℕ) : Finset (Word m) :=
  Finset.univ.filter fun a => ∃ z ∈ T.val, clip m z = a

theorem mem_level {T : Sacks.Poset} {m : ℕ} {a : Word m} :
    a ∈ level T m ↔ ∃ z ∈ T.val, clip m z = a := by simp [level]

def above {n m : ℕ} (a : Word n) (L : Finset (Word m)) : Finset (Word m) :=
  L.filter fun b => clip n (pad b) = a

theorem many_above (T : Sacks.Poset) (n N : ℕ) (a : Word n) :
    ∃ m, ∀ l ≥ m, a ∈ level T n → N ≤ (above a (level T l)).card := by
  by_cases ha : a ∈ level T n
  · obtain ⟨z,hz,rfl⟩ := mem_level.mp ha
    obtain ⟨S,le,hS⟩ := restrict T hz n
    have : Infinite S.val := Set.infinite_coe_iff.mpr
      (fun fin => Sacks.uncountable S fin.countable)
    let e := Infinite.natEmbedding S.val
    let f (i : Fin N) := (e i.val).val
    have inj : Function.Injective f := Subtype.val_injective.comp
      (e.injective.comp Fin.val_injective)
    obtain ⟨m,hm⟩ := distinguish f inj
    refine ⟨max n m,fun l hl _ => ?_⟩
    have nl := (le_max_left n m).trans hl
    have mem (i : Fin N) : clip l (f i) ∈ above (clip n z) (level T l) := by
      refine Finset.mem_filter.mpr ⟨mem_level.mpr ⟨f i,le (e i.val).property,rfl⟩,?_⟩
      exact ((hS _ (e i.val).property).trans
        ((Agree.pad_clip l (f i)).shorten nl)).symm.clip_eq
    let g (i : Fin N) : above (clip n z) (level T l) := ⟨_,mem i⟩
    have gi : Function.Injective g := fun _ _ eq =>
      hm l ((le_max_right n m).trans hl) (congrArg Subtype.val eq)
    simpa only [Fintype.card_fin,Fintype.card_coe] using Fintype.card_le_of_injective g gi
  exact ⟨0,fun _ _ h => (ha h).elim⟩

def Ample (T : Sacks.Poset) (n l : ℕ) : Prop :=
  n < l ∧ ∀ a ∈ level T n, 2 * (n+1) ≤ (above a (level T l)).card

theorem ample_length (T : Sacks.Poset) (n : ℕ) :
    ∃ m, ∀ l ≥ m, Ample T n l := by
  choose m hm using many_above T n (2 * (n+1))
  obtain ⟨r,hr⟩ := Finite.exists_le m
  exact ⟨max (n+1) r,fun l hl =>
    ⟨(le_max_left _ _).trans hl,fun a => hm a _ ((hr a).trans ((le_max_right _ _).trans hl))⟩⟩

/-- Uniformly split all sufficiently large sets in a finite list. -/
theorem color_list {A : Type} (F : Finset (Finset A)) (N : ℕ) (bound : F.card ≤ N) :
    ∃ c : A → Bool, ∀ s ∈ F, 2 * N ≤ s.card → ∀ b, ∃ a ∈ s, c a = b := by
  let G := F.filter fun s => 2 * N ≤ s.card
  let t (p : Bool × G) := p.2.val
  have hall (S : Finset (Bool × G)) : S.card ≤ (S.biUnion t).card := by
    rcases S.eq_empty_or_nonempty with h|⟨p,hp⟩
    · simp [h]
    have size : Fintype.card (Bool × G) ≤ 2 * N := by
      rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
      exact Nat.mul_le_mul_left _ ((Finset.card_filter_le _ _).trans bound)
    have h : 2 * N ≤ (t p).card := (Finset.mem_filter.mp p.2.property).2
    exact S.card_le_univ.trans (size.trans (h.trans
      (Finset.card_le_card (Finset.subset_biUnion_of_mem t hp))))
  -- The index Bool × G is finite, even when the ambient type A is infinite.
  obtain ⟨pick,inj,mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' t).mp hall
  refine ⟨Function.extend pick Prod.fst (fun _ => false),fun s hs big b => ?_⟩
  let p : Bool × G := (b,⟨s,Finset.mem_filter.mpr ⟨hs,big⟩⟩)
  exact ⟨pick p,mem p,inj.extend_apply _ _ p⟩

/-- One clopen test works for every tree with its level on this list. -/
theorem simultaneous (n m : ℕ) (F : Finset (Finset (Word m))) (bound : F.card ≤ n+1) :
    ∃ test : Test, (∀ x y, Agree m x y → test x = test y) ∧
      ∀ T : Sacks.Poset, level T m ∈ F → Ample T n m →
        ∀ x ∈ T.val, ∀ b : Bool, ∃ y ∈ T.val, Agree n x y ∧ test y = b := by
  choose c hc using fun a : Word n => color_list (F.image (above a)) (n+1)
    (Finset.card_image_le.trans bound)
  let f (w : Word m) := c (clip n (pad w)) w
  have cont : Continuous f := continuous_of_discreteTopology
  refine ⟨⟨f ∘ clip m,cont.comp (clip_cont m)⟩,fun x y e => congrArg f e.clip_eq,?_⟩
  intro T mem ample x hx b
  have ma : clip n x ∈ level T n := mem_level.mpr ⟨x,hx,rfl⟩
  obtain ⟨w,hw,e⟩ := hc (clip n x) _ (Finset.mem_image_of_mem (above (clip n x)) mem)
    (ample.2 _ ma) b
  obtain ⟨wl,wp⟩ := Finset.mem_filter.mp hw
  obtain ⟨y,hy,rfl⟩ := mem_level.mp wl
  refine ⟨y,hy,?_,?_⟩
  · exact (Agree.of_clip wp.symm).trans ((Agree.pad_clip m y).shorten ample.1.le).symm
  change c (clip n (pad (clip m y))) (clip m y) = b
  rw [wp]
  exact e

end
end InfinitaryCombinatorics.Formalizations.CHBracket.TestStep
