import InfinitaryCombinatorics.PCF.FullGraphSpectrum

/-!
# A single graph at a generator limit

Start with any ultrafilter U. A support of minimum size κ lets us
make all selected traces stable under arbitrary κ-sized thinnings.
The graph after pasting realizes the same label, not necessarily
with the initial U. In contrast to a graph sum with prescribed
inner U, the new witness has only one height at each site.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I A : Type u} {U : Ideal I} {T : Set I} {τ : Cardinal.{u}}
  {a : A → Cardinal.{u}} {B : Cardinal.{u} → Set A}
  {H : I → Set ℕ} {r : I → ℕ → A}

/-- Localize to graphs admitting stable spectra on minimum-size
large sets. Individual stable refinements need not be U-large. -/
theorem stable_traces_of_generator_limit (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hk : ℵ₀ ≤ #T) (hp' : ∀ i, #T < a i) (ht : U.Eventually T)
    (hm : ∀ S : Set I, U.Eventually S → #T ≤ #S)
    (hh : U.Eventually fun i => IsCofinal {n ∈ H i | r i n ∈ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν) :
    ∃ (Y : Type u) (F : Y → Set I) (w : Y → I → ℕ) (b : Y → Cardinal.{u}),
      #Y ≤ #T ∧ (∀ y, F y ⊆ T) ∧ (∀ y, ∀ i ∈ F y, w y i ∈ H i ∧ r i (w y i) ∈ B τ) ∧
      (∀ y, FullStableTrace a (fun i => r i (w y i)) #T (F y) (b y)) ∧
      Possible b τ := by
  classical
  let X := {q : (I → ℕ) × Set I // (q.2 ⊆ T) ∧
    (∀ i ∈ q.2, q.1 i ∈ H i ∧ r i (q.1 i) ∈ B τ) ∧
    ∃ ν, FullStableTrace a (fun i => r i (q.1 i)) #T q.2 ν}
  let L := {S : Set I // U.Eventually S} × (I → ℕ)
  let l₀ : L := (⟨T,ht⟩,fun _ => 0)
  letI : Nonempty L := ⟨l₀⟩
  let P (l : L) := {x : X | x.val.2 ⊆ l.1.val ∧ ∀ i ∈ x.val.2, l.2 i ≤ x.val.1 i}
  have hn (l) : (P l).Nonempty := by
    let R := {i ∈ T ∩ l.1.val | IsCofinal {n ∈ H i | r i n ∈ B τ}}
    have he : U.Eventually R := U.eventually_and (U.eventually_and ht l.1.property) hh
    have ex (i : I) : ∃ n : ℕ, i ∈ R → n ∈ H i ∧ r i n ∈ B τ ∧ l.2 i ≤ n := by
      by_cases hi : i ∈ R
      · obtain ⟨n,⟨h₁,h₂⟩,h₃⟩ := hi.2 (l.2 i)
        exact ⟨n,fun _ => ⟨h₁,h₂,h₃⟩⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose f hf using ex
    obtain ⟨S,hS,ν,hν⟩ := full_stable_trace hr hp (fun i => r i (f i))
      (aleph0_pos.trans_le hk) (hm R he)
    let x : X := ⟨(f,S),fun _ hi => (hS hi).1.1,
      fun i hi => ⟨(hf i (hS hi)).1,(hf i (hS hi)).2.1⟩,ν,hν⟩
    exact ⟨x,fun _ hi => (hS hi).1.2,fun i hi => (hf i (hS hi)).2.2⟩
  have hd (l m : L) : ∃ j, P j ⊆ P l ∩ P m := by
    refine ⟨(⟨l.1.val ∩ m.1.val,U.eventually_and l.1.property m.1.property⟩,l.2 ⊔ m.2),?_⟩
    rintro x ⟨hs,he⟩
    exact ⟨⟨fun _ hi => (hs hi).1,fun i hi => (le_sup_left.trans (he i hi))⟩,
      fun _ hi => (hs hi).2,fun i hi => (le_sup_right.trans (he i hi))⟩
  choose b hb using fun x : X => x.property.2.2
  have ho (x : X) : OnSupport a ((fun i => r i (x.val.1 i)) '' x.val.2) (b x) :=
    (hb x).2 _ Subset.rfl (hb x).1
  have hrb (x : X) : (b x).IsRegular := ((possible_restrict_iff hr _).mpr (ho x)).1
  choose V hv he hs using ho
  have hv' (x : X) := ((hv x).small_or_compl_small _).resolve_left (he x)
  let W := range (fun z : T × ℕ => r z.1.val z.2)
  have hw : #W ≤ #T := by
    apply mk_range_le.trans
    simp only [mk_prod,mk_nat,lift_uzero,lift_aleph0]
    exact (mul_le_mul' le_rfl hk).trans_eq (mul_eq_self hk)
  have hW (x : X) : (V x).Eventually W := by
    apply (V x).eventually_mono (hv' x)
    rintro _ ⟨i,hi,rfl⟩
    exact ⟨(⟨i,x.property.1 hi⟩,x.val.1 i),rfl⟩
  have hE (x : X) : (V x).Eventually (B τ) := by
    apply (V x).eventually_mono (hv' x)
    rintro _ ⟨i,hi,rfl⟩
    exact (x.property.2.1 i hi).2
  have ha (ν) (hν : ν < τ) : ∃ l, ∀ x ∈ P l, (V x).Small (B ν) := by
    let Z := {i | ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν}
    have ex (i : I) : ∃ m : ℕ, i ∈ Z → ∀ n ≥ m, n ∈ H i → r i n ∉ B ν := by
      by_cases hi : i ∈ Z
      · obtain ⟨m,hm⟩ := hi
        exact ⟨m,fun _ => hm⟩
      exact ⟨0,fun h => (hi h).elim⟩
    choose g hg using ex
    refine ⟨(⟨Z,hl ν hν⟩,g),fun x hx => ?_⟩
    apply (V x).subset_small (hv' x)
    rintro _ h ⟨i,hi,rfl⟩
    exact hg i (hx.1 hi) _ (hx.2 i hi) (x.property.2.1 i hi).1 h
  obtain ⟨Y,_,hy,hY⟩ := smallOn_of_generator_limit P hn hd hk hw hr hp' hp hB
    hv hs hW hE ha l₀
  have hpY := (possible_restrict_iff hrb Y).mpr hY
  exact ⟨Y,fun y => y.val.val.2,fun y => y.val.val.1,fun y => b y.val,hy,
    fun y => y.val.property.1,fun y => y.val.property.2.1,fun y => hb y.val,hpY⟩

/-- Combine the stable pieces on one height graph. -/
theorem single_graph_limit (hr : ∀ i, (a i).IsRegular)
    (hp : ∀ i, #A < a i) (hB : JechSystem a B)
    (hk : ℵ₀ ≤ #T) (hp' : ∀ i, #T < a i) (ht : U.Eventually T)
    (hm : ∀ S : Set I, U.Eventually S → #T ≤ #S)
    (hh : U.Eventually fun i => IsCofinal {n ∈ H i | r i n ∈ B τ})
    (hl : ∀ ν < τ, U.Eventually fun i => ∃ m : ℕ, ∀ n ≥ m, n ∈ H i → r i n ∉ B ν) :
    ∃ (g : I → ℕ) (S : Set I), S ⊆ T ∧ (∀ i ∈ S, g i ∈ H i ∧ r i (g i) ∈ B τ) ∧
      OnSupport a ((fun i => r i (g i)) '' S) τ := by
  obtain ⟨Y,F,w,b,hy,hF,hw,hb,hpY⟩ :=
    stable_traces_of_generator_limit hr hp hB hk hp' ht hm hh hl
  obtain ⟨g,S,hS,hg,hg'⟩ := paste_graph_spectrum (r := r) (w := w) hr hk hp' hy hF hb hpY
  refine ⟨g,S,hS,fun i hi => ?_,hg'⟩
  obtain ⟨y,hi',e⟩ := hg i hi
  rw [e]
  exact hw y i hi'

end InfinitaryCombinatorics.PCF
