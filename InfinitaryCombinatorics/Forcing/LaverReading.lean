import InfinitaryCombinatorics.Forcing.LaverFusion
import InfinitaryCombinatorics.Forcing.SlalomProperties

/-! Finite decision without moving the stem, then simultaneous
slalom reading of any pointwise bounded name. -/
namespace InfinitaryCombinatorics.Forcing.Laver
open Invariants Set Filter

theorem pure_finite (p : Poset) (A : Set Algebra) (fin : A.Finite)
    (total : cone p ≤ ⨆ a : A, a.val) :
    ∃ q, Pure q p ∧ ∃ a ∈ A, cone q ≤ a := by
  apply pure_refine
  · intro r l
    obtain ⟨q,u,a,h⟩ := cone_le_iSup_iff.mp total r l
    exact ⟨q,u,a.val,a.property,h⟩
  intro I inf f
  let _ := fin.to_subtype
  let _ := inf.to_subtype
  obtain ⟨a,h⟩ := Finite.exists_infinite_fiber f
  let J := f ⁻¹' {a}
  have hj : J.Infinite := Set.infinite_coe_iff.mp h
  refine ⟨a.val,a.property,Subtype.val '' J,hj.image Subtype.val_injective.injOn,?_⟩
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,rfl,(congrArg Subtype.val (show f i = a from hi)).le⟩

private theorem initial (p : Poset) (v : ℕ → ℕ → Algebra) (f : ℕ → ℕ)
    (bound : ∀ n, cone p ≤ belowAt v n (f n)) (N : ℕ) :
    ∃ q, Pure q p ∧ ∀ n < N, ∃ a, cone q ≤ v n a := by
  induction N with
  | zero => exact ⟨p,⟨le_rfl,rfl⟩,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ N ih =>
    obtain ⟨r,hr,old⟩ := ih
    let A := v N '' Iic (f N)
    have total : cone r ≤ ⨆ a : A, a.val :=
      (cone_mono hr.1).trans ((bound N).trans (iSup_le fun i => iSup_le fun hi =>
        le_iSup_of_le (⟨v N i,mem_image_of_mem _ hi⟩ : A) le_rfl))
    obtain ⟨q,hq,_,⟨a,_,rfl⟩,h⟩ := pure_finite r A ((finite_Iic _).image _) total
    refine ⟨q,⟨hq.1.trans hr.1,hq.2.trans hr.2⟩,fun n hn => ?_⟩
    rcases (Nat.le_of_lt_succ hn).eq_or_lt with rfl | lt
    · exact ⟨a,h⟩
    obtain ⟨b,hb⟩ := old n lt
    exact ⟨b,(cone_mono hq.1).trans hb⟩

theorem laver : LaverProperty Algebra := by
  classical
  intro h pos grow v _ b nz f bound
  obtain ⟨_,⟨p,rfl⟩,pb⟩ := cone_dense.2 _ nz
  choose cutAt hc using fun k : ℕ =>
    eventually_atTop.1 (grow.eventually (eventually_ge_atTop (k+2)))
  have step (k : ℕ) (x : Frame) : ∃ q, Keeps x q ∧
      (cone x.p ≤ b → ∀ n < cutAt k, ∃ F : Finset ℕ, F.card ≤ x.F.card ∧
        cone q ≤ event (v n) (· ∈ F)) := by
    by_cases l : cone x.p ≤ b
    case neg => exact ⟨x.p,⟨⟨le_rfl,rfl⟩,x.sub⟩,fun e => (l e).elim⟩
    choose t ht dec using fun i : x.F => initial (cut x.p i.val (x.sub _ i.property)) v f
      (fun n => (cone_mono (cut_le _)).trans (l.trans (bound n))) (cutAt k)
    obtain ⟨q,keep,u⟩ := graft x t (fun i => (ht i).1.trans (cut_le _)) (fun i => (ht i).2)
    refine ⟨q,keep,fun _ n hn => ?_⟩
    choose a ha using fun i => dec i n hn
    refine ⟨Finset.univ.image a,Finset.card_image_le.trans (by simp),u.trans (iSup_le fun i => ?_)⟩
    exact (ha i).trans (le_iSup_of_le (a i)
      (le_iSup_of_le (Finset.mem_image_of_mem _ (Finset.mem_univ i)) le_rfl))
  choose play keep read using step
  obtain ⟨q,l,X,start,next⟩ := fusion p play keep
  have le (k) : cone (X k).p ≤ b := by
    induction k with
    | zero => rwa [start]
    | succ k ih => rw [(next k).1]; exact (cone_mono (keep k _).1.1).trans ih
  have localize (n) : ∃ F : Finset ℕ, F.card ≤ h n ∧ cone q ≤ event (v n) (· ∈ F) := by
    let k := h n - 1
    have nk : n < cutAt k := by
      by_contra! ge
      have := hc k n ge
      unfold k at this
      omega
    obtain ⟨F,small,u⟩ := read k _ (le k) n nk
    exact ⟨F,small.trans ((next k).2.1.trans (by have := pos n; unfold k; omega)),
      (cone_mono (next k).2.2).trans u⟩
  choose S width hit using localize
  exact ⟨_,(cone_mono l).trans pb,cone_pos q,⟨S,width⟩,hit⟩

end InfinitaryCombinatorics.Forcing.Laver
