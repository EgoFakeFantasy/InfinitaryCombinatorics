import InfinitaryCombinatorics.MAD.Laflamme
import InfinitaryCombinatorics.MAD.SacksNewReal
import InfinitaryCombinatorics.MAD.WeakTightTest
import InfinitaryCombinatorics.Partitions.Ramsey

/-!
# A common tall obstruction for three MAD properties

Guzmán, *There is a ⁺-Ramsey MAD family*, Corollary 27.
Take the intersection after transporting the two test ideals to the
same integers. Tallness of the Sacks trace follows by Ramsey for pairs;
a homogeneous infinite subfamily admits at most one recurrent branch.
All three conclusions hold for the very same family.
-/
namespace InfinitaryCombinatorics
open Set SetIdeal

namespace Forcing.Sacks

private def compatible (a b : List Bool) : Prop :=
  ∃ z : Space, PiNat.res z a.length = a ∧ PiNat.res z b.length = b

private theorem visit_agreement {T : Set (List Bool)}
    (H : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → compatible a b) :
    (visits T).Subsingleton := by
  intro x hx y hy
  funext i
  obtain ⟨n,hn,ha⟩ := hx (i+1)
  obtain ⟨m,hm,hb⟩ := hy (n+1)
  have ne : PiNat.res x n ≠ PiNat.res y m := by
    intro eq
    have l := congrArg List.length eq
    simp only [PiNat.res_length] at l
    omega
  obtain ⟨z,hs,ht⟩ := H _ ha _ hb ne
  rw [PiNat.res_length] at hs ht
  exact (PiNat.res_eq_res.mp hs (show i < n by omega)).symm.trans
    (PiNat.res_eq_res.mp ht (show i < m by omega))

theorem tall_trace : Tall trace := by
  classical
  intro W hw
  letI : Infinite W := hw.to_subtype
  let c : PairColoring W Bool :=
    ⟨fun a b => decide (compatible a.val b.val), fun a b => by
      have he : compatible a.val b.val ↔ compatible b.val a.val := by
        constructor <;> rintro ⟨z,ha,hb⟩ <;> exact ⟨z,hb,ha⟩
      simp only [he]⟩
  obtain ⟨R,hr,k,hk⟩ := ramsey_pairs c
  let T := Subtype.val '' R
  have all (a : List Bool) (ha : a ∈ T) (b : List Bool) (hb : b ∈ T) (ne : a ≠ b) :
      decide (compatible a b) = k := by
    obtain ⟨u,hu,rfl⟩ := ha
    obtain ⟨v,hv,rfl⟩ := hb
    exact hk u hu v hv (fun eq => ne (congrArg Subtype.val eq))
  refine ⟨T,image_subset_iff.mpr (fun a _ => a.property),
    hr.image Subtype.val_injective.injOn,trace_small.mpr ?_⟩
  rcases (visits T).eq_empty_or_nonempty with he|⟨x,hx⟩
  · rw [he]; exact countable_empty
  obtain ⟨n,_,ha⟩ := hx 0
  obtain ⟨m,hm,hb⟩ := hx (n+1)
  have ne : PiNat.res x n ≠ PiNat.res x m := by
    intro eq
    have l := congrArg List.length eq
    simp only [PiNat.res_length] at l
    omega
  have hc : compatible (PiNat.res x n) (PiNat.res x m) :=
    ⟨x,by rw [PiNat.res_length],by rw [PiNat.res_length]⟩
  have h : k = true := (all _ ha _ hb ne).symm.trans (decide_eq_true hc)
  exact (visit_agreement fun a ha b hb ne => of_decide_eq_true
    ((all a ha b hb ne).trans h)).countable

end Forcing.Sacks

namespace SetIdeal

theorem tall_wt : Tall wtIdeal := by
  intro s hs
  by_cases h : ∀ n : ℕ, {t | (n,t) ∈ s}.Finite
  · refine ⟨s,Subset.rfl,hs,(wt_small _).mpr ⟨fun n => ?_,?_⟩⟩
    · refine finite_empty.subset fun i hi => hi ?_
      exact (h n).preimage (f := Prod.mk i) (fun _ _ _ _ e => congrArg Prod.snd e)
    · exact finite_empty.subset fun n hn => hn (h n)
  push Not at h
  obtain ⟨n,hn⟩ := h
  obtain ⟨t,ht,hi,hts⟩ := finiteSquare_tall {y | (n,y) ∈ s} hn
  have inj : Function.Injective (Prod.mk n : ℕ × ℕ → ℕ × ℕ × ℕ) :=
    fun _ _ e => congrArg Prod.snd e
  refine ⟨Prod.mk n '' t,image_subset_iff.mpr ht,hi.image inj.injOn,
    (wt_small _).mpr ⟨fun m => ?_,?_⟩⟩
  · refine ((finiteSquare_small t).mp hts).subset ?_
    intro i hi' hf
    apply hi'
    refine hf.subset ?_
    rintro j ⟨w,hw,eq⟩
    have e : w = (i,j) := congrArg Prod.snd eq
    change (i,j) ∈ t
    exact e ▸ hw
  · refine (finite_singleton n).subset ?_
    intro m hm
    obtain ⟨v,w,hw,eq⟩ := hm.nonempty
    exact congrArg Prod.fst eq.symm

def joint {X : Type} (I J : SetIdeal X) : SetIdeal X where
  Small s := I.Small s ∧ J.Small s
  empty_small := ⟨I.empty_small,J.empty_small⟩
  subset_small h he := ⟨I.subset_small h.1 he, J.subset_small h.2 he⟩
  union_small h k := ⟨I.union_small h.1 k.1, J.union_small h.2 k.2⟩

theorem Tall.joint {X : Type} {I J : SetIdeal X} (h : Tall I) (k : Tall J) :
    Tall (SetIdeal.joint I J) := by
  intro s hs
  obtain ⟨t,ht,hi,he⟩ := h s hs
  obtain ⟨u,hu,hui,hue⟩ := k t hi
  exact ⟨u,hu.trans ht,hui,I.subset_small he (fun _ x => hu x),hue⟩

theorem Tall.pushEquiv {X Y : Type} {I : SetIdeal X} (h : Tall I) (e : X ≃ Y) :
    Tall (I.pushforward e) := by
  intro s hs
  have hi : (e ⁻¹' s).Infinite := by
    intro hf
    exact hs ((hf.image e).subset (fun y hy => ⟨e.symm y,by simpa using hy, e.apply_symm_apply _⟩))
  obtain ⟨t,ht,ht',he⟩ := h _ hi
  refine ⟨e '' t,image_subset_iff.mpr ht,ht'.image e.injective.injOn,?_⟩
  change I.Small (· ∈ (e ⁻¹' (e '' t) : Set X))
  rwa [preimage_image_eq _ e.injective]

end SetIdeal

namespace MADTheory
open Forcing Forcing.Sacks

theorem triple_obstruction :
    ∃ I : SetIdeal ℕ, Tall I ∧ ∀ A, MAD A → SmallFamily I A →
      ByNewReal (generatedIdeal A) ∧ Destroys (generatedIdeal A) (⊤ : Algebra) ∧
        ¬ Laflamme A ∧ ¬ WeaklyTight A := by
  classical
  obtain ⟨e⟩ : Nonempty (List Bool ≃ ℕ) := inferInstance
  let d := Denumerable.eqv (ℕ × ℕ × ℕ)
  refine ⟨_,dyadic_tall.joint ((tall_trace.pushEquiv e).joint (tall_wt.pushEquiv d)),?_⟩
  intro A ha hh
  have kt : Katetov (generatedIdeal A) trace :=
    ⟨e,katetovMap_generated_iff.mpr ⟨fun n => trace.subset_small (trace_admissible.2 (e.symm n))
      (fun i h => (e.eq_symm_apply.mpr h : i = e.symm n)),fun a h => (hh a h).2.1⟩⟩
  have kw : Katetov (generatedIdeal A) wtIdeal :=
    ⟨d,katetovMap_generated_iff.mpr ⟨fun n => wtIdeal.subset_small (wt_admissible.2 (d.symm n))
      (fun i h => (d.eq_symm_apply.mpr h : i = d.symm n)),fun a h => (hh a h).2.2⟩⟩
  have hj := generated_admissible ha.1
  exact ⟨(new_real_iff_trace hj).mpr kt,
    (sacks_local_iff_top hj).mp ((sacks_iff_trace hj).mpr kt),
    not_laflamme_of_width (fun a h => (hh a h).1),
    fun h => (weaklyTight_iff_not_wt ha.1).mp h kw⟩

end MADTheory
end InfinitaryCombinatorics
