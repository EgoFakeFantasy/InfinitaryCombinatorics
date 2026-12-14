import InfinitaryCombinatorics.MAD.Vietoris

/-!
# Fixed and simultaneous ultrafilter pseudocompactness

We work with open sets, not convergent sequences of arbitrary points.
On the actual Vietoris hyperspace a single fixed ultrafilter works in both
directions. We give a direct proof using finite lower-hit neighbourhoods.
See Corral–Rodrigues, arXiv:2309.03405v2, Proposition 13 and Corollary 14.
-/

namespace InfinitaryCombinatorics
open Set Topology Filter

/-- The remainder ω* in the ultrafilter presentation. -/
abbrev FreeUltra := {p : Ultrafilter ℕ // (p : Filter ℕ) ≤ atTop}

variable {X : Type*} [TopologicalSpace X] {p : FreeUltra}

/-- Every open neighbourhood meets the sequence on a set of indices in p. -/
def OpenPLimit (p : FreeUltra) (V : ℕ → Set X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U → ∀ᶠ n in (p.val : Filter ℕ), (V n ∩ U).Nonempty

/-- The ultrafilter is fixed *before* choosing the open sets. -/
def PPseudocompact (p : FreeUltra) (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ V : ℕ → Set X, (∀ n, IsOpen (V n) ∧ (V n).Nonempty) → ∃ x, OpenPLimit p V x

/-- One ultrafilter from S must work for every row of the given array. -/
def SimultaneousPseudo (ι : Type*) (S : Set FreeUltra) (X : Type*)
    [TopologicalSpace X] : Prop :=
  ∀ V : ι → ℕ → Set X, (∀ i n, IsOpen (V i n) ∧ (V i n).Nonempty) →
    ∃ p ∈ S, ∀ i, ∃ x, OpenPLimit p (V i) x

theorem PPseudocompact.pseudocompact (h : PPseudocompact p X) : Pseudocompact X := by
  intro f hf
  by_contra! hu
  obtain ⟨x,hx⟩ := h (fun n => {y | (n : ℝ) < |f y|}) fun n =>
    ⟨isOpen_lt continuous_const hf.abs, hu n⟩
  obtain ⟨N,hN⟩ := exists_nat_gt |f x|
  obtain ⟨n,hn,y,hy,hy'⟩ := (((eventually_ge_atTop N).filter_mono p.property).and
    (hx {y | |f y| < (N : ℝ)} (isOpen_lt hf.abs continuous_const) hN)).exists
  exact (show (n : ℝ) < |f y| from hy).not_ge
    (le_trans (le_of_lt (show |f y| < (N : ℝ) from hy')) (Nat.cast_le.mpr hn))

theorem OpenPLimit.of_selection {V : ℕ → Set X} {x : X} {f : ℕ → X}
    (hf : ∀ n, f n ∈ V n) (ht : Tendsto f (p.val : Filter ℕ) (𝓝 x)) :
    OpenPLimit p V x :=
  fun _ ho hx => (ht.eventually (ho.mem_nhds hx)).mono fun n hn => ⟨f n,hf n,hn⟩

theorem openPLimit_singletons {x : X} {f : ℕ → X} :
    OpenPLimit p (fun n => {f n}) x ↔ Tendsto f (p.val : Filter ℕ) (𝓝 x) := by
  refine ⟨fun h => ?_, OpenPLimit.of_selection (fun _ => rfl)⟩
  refine tendsto_nhds.mpr fun U hu hx => ?_
  exact (h U hu hx).mono fun _ hn => singleton_inter_nonempty.mp hn

theorem pPseudo_iff_dense {α : Type*} {d : α → X}
    (hd : DenseRange d) (ho : ∀ i, IsOpen {d i}) :
    PPseudocompact p X ↔ ∀ f : ℕ → α, ∃ x, Tendsto (d ∘ f) (p.val : Filter ℕ) (𝓝 x) := by
  constructor
  · intro h f
    obtain ⟨x,hx⟩ := h (fun n => {d (f n)}) fun n => ⟨ho _, singleton_nonempty _⟩
    exact ⟨x,openPLimit_singletons.mp hx⟩
  · intro h V hv
    choose f hf using fun n => hd.exists_mem_open (hv n).1 (hv n).2
    obtain ⟨x,hx⟩ := h f
    exact ⟨x, OpenPLimit.of_selection hf hx⟩

theorem simultaneous_iff_some_p {α : Type*} {d : α → X}
    (hd : DenseRange d) (ho : ∀ i, IsOpen {d i}) (S : Set FreeUltra) :
    SimultaneousPseudo (ℕ → α) S X ↔ ∃ p ∈ S, PPseudocompact p X := by
  constructor
  · intro h
    obtain ⟨p,hp,ht⟩ := h (fun f n => {d (f n)}) fun _ _ => ⟨ho _,singleton_nonempty _⟩
    refine ⟨p,hp,(pPseudo_iff_dense hd ho).mpr fun f => ?_⟩
    obtain ⟨x,hx⟩ := ht f
    exact ⟨x,openPLimit_singletons.mp hx⟩
  · rintro ⟨p,hp,h⟩ V hv
    exact ⟨p,hp,fun i => h _ (hv i)⟩

namespace Exp
variable [T1Space X]

/-- Realize a finite set of lower requirements inside an upper open set. -/
private theorem finite_witness {u v : Set (Set X)} (hu : u.Finite) (hv : v.Finite)
    (hne : u.Nonempty) (hi : ∀ U ∈ u, (U ∩ ⋃₀ v).Nonempty)
    (hj : ∀ V ∈ v, (V ∩ ⋃₀ u).Nonempty) :
    ∃ K : Exp X, K.points ⊆ ⋃₀ u ∧ (∀ U ∈ u, (K.points ∩ U).Nonempty) ∧
      K.points ⊆ ⋃₀ v ∧ ∀ V ∈ v, (K.points ∩ V).Nonempty := by
  haveI : Nonempty X := by
    obtain ⟨U,hU⟩ := hne
    exact (hi U hU).to_subtype.map Subtype.val
  choose! f hf using hi
  choose! g hg using hj
  let K : Exp X := ⟨f '' u ∪ g '' v,(hne.image _).inl,
    ((hu.image _).union (hv.image _)).isClosed⟩
  refine ⟨K,?_,fun U hU => ⟨f U,Or.inl (mem_image_of_mem _ hU),(hf U hU).1⟩,?_,
    fun V hV => ⟨g V,Or.inr (mem_image_of_mem _ hV),(hg V hV).1⟩⟩
  · rintro _ (⟨U,hU,rfl⟩ | ⟨V,hV,rfl⟩)
    · exact ⟨U,hU,(hf U hU).1⟩
    · exact (hg V hV).2
  · rintro _ (⟨U,hU,rfl⟩ | ⟨V,hV,rfl⟩)
    · exact (hf U hU).2
    · exact ⟨V,hV,(hg V hV).1⟩

/-- For every sequence of opens, the closure of *all* possible selector limits
is a Vietoris limit. No sequentiality or uniform bound on the finite bases is used. -/
theorem pPseudo_iff : PPseudocompact p (Exp X) ↔ PPseudocompact p X := by
  classical
  constructor
  · intro h U hu
    let V (n : ℕ) := {K : Exp X | K.points ⊆ U n}
    have hv (n : ℕ) : IsOpen (V n) ∧ (V n).Nonempty := by
      obtain ⟨x,hx⟩ := (hu n).2
      exact ⟨isOpen_upper (hu n).1,⟨{x},singleton_nonempty _,isClosed_singleton⟩,
        singleton_subset_iff.mpr hx⟩
    obtain ⟨K,hK⟩ := h V hv
    obtain ⟨x,hx⟩ := K.nonempty
    refine ⟨x,fun W hw hW => ?_⟩
    filter_upwards [hK _ (isOpen_hit hw) ⟨x,hx,hW⟩] with _ hn
    obtain ⟨L,hL,y,hy,hy'⟩ := hn
    exact ⟨y,hL hy,hy'⟩
  · intro h V hv
    choose D hD using fun n => (hv n).2
    choose u hf ho hs hi hb using fun n => neighbourhood ((hv n).1.mem_nhds (hD n))
    have hn (n : ℕ) : (u n).Nonempty := by
      obtain ⟨x,hx⟩ := (D n).nonempty
      obtain ⟨W,hW,_⟩ := hs n hx
      exact ⟨W,hW⟩
    choose f hfu using hn
    let S := {x : X | ∃ g : ℕ → Set X, (∀ n, g n ∈ u n) ∧ OpenPLimit p g x}
    obtain ⟨x,hx⟩ := h f fun n => ⟨ho n _ (hfu n), (hi n _ (hfu n)).right⟩
    let K : Exp X := ⟨closure S,⟨x,subset_closure ⟨f,hfu,hx⟩⟩,isClosed_closure⟩
    refine ⟨K,fun W hw hW => ?_⟩
    obtain ⟨v,hv',ho',hs',hi',hb'⟩ := neighbourhood (hw.mem_nhds hW)
    have upper : ∀ᶠ n in (p.val : Filter ℕ), ∀ U ∈ u n, (U ∩ ⋃₀ v).Nonempty := by
      have aux (n : ℕ) :
          ∃ U ∈ u n, (U ∩ ⋃₀ v).Nonempty → ∀ B ∈ u n, (B ∩ ⋃₀ v).Nonempty := by
        by_cases hh : ∀ B ∈ u n, (B ∩ ⋃₀ v).Nonempty
        · exact ⟨f n,hfu n,fun _ => hh⟩
        push Not at hh
        obtain ⟨B,hB,hno⟩ := hh
        exact ⟨B,hB,fun hhit => False.elim (hhit.ne_empty hno)⟩
      choose g hg hgg using aux
      obtain ⟨y,hy⟩ := h g fun n => ⟨ho n _ (hg n), (hi n _ (hg n)).right⟩
      exact (hy _ (isOpen_sUnion ho') (hs' (subset_closure (s := S) ⟨g,hg,hy⟩))).mono hgg
    have lower : ∀ᶠ n in (p.val : Filter ℕ), ∀ B ∈ v, (B ∩ ⋃₀ u n).Nonempty := by
      refine (eventually_all_finite hv').mpr fun B hB => ?_
      obtain ⟨y,hy,hy'⟩ := hi' B hB
      obtain ⟨z,hz,g,hg,hgz⟩ := mem_closure_iff.mp (show y ∈ closure S from hy) _ (ho' B hB) hy'
      filter_upwards [hgz B (ho' B hB) hz] with n hh
      obtain ⟨a,ha,hb⟩ := hh
      exact ⟨a,hb,g n,hg n,ha⟩
    filter_upwards [upper, lower] with n hu hl
    obtain ⟨L,hl₁,hl₂,hl₃,hl₄⟩ := finite_witness (hf n) hv' ⟨f n,hfu n⟩ hu hl
    exact ⟨L,hb n L hl₁ hl₂,hb' L hl₃ hl₄⟩

end Exp

end InfinitaryCombinatorics
