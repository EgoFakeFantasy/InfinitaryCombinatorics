import InfinitaryCombinatorics.PCF.SplitOrder

/-!
# True cofinality in both directions
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {I X : Type u} {J : Ideal I} {K : Ideal X}
  {a : I → Cardinal.{u}} {b : X → Cardinal.{u}} {Φ : Section a → Section b}
  {E : Set I} {D : I → Ideal X} {π : X → I} {τ : Cardinal.{u}}

theorem SplitOrder.tcf (w : SplitOrder J K a b Φ)
    (hj : J.IsProper) (hk : K.IsProper)
    (ha : ∀ i, (a i).IsRegular) (hb : ∀ j, (b j).IsRegular) :
    HasTrueCofinality (frame a J) (length τ) ↔
      HasTrueCofinality (frame b K) (length τ) := by
  constructor
  · intro h
    have ht := true_length_regular ha hj h
    obtain ⟨s,hs,hc⟩ := (tcf_iff_strict_sequence ha hj ht).mp h
    refine (tcf_iff_strict_sequence hb hk ht).mpr
      ⟨fun x => Φ (s x),fun _ _ he => (w.strict _ _).mp (hs he),?_⟩
    intro z
    obtain ⟨y,hy⟩ := w.cofinal z
    obtain ⟨x,hx⟩ := hc y
    exact ⟨x,K.eventually_mono (K.eventually_and hy ((w.strict _ _).mp hx))
      fun _ h => h.1.trans h.2⟩
  intro h
  have ht := true_length_regular hb hk h
  obtain ⟨s,hs,hc⟩ := (tcf_iff_strict_sequence hb hk ht).mp h
  choose y hy using fun x => w.cofinal (s x)
  choose d hd using fun x => hc (Φ (y x))
  obtain ⟨f,hf,hskip⟩ := split_order_skip ht d
  refine (tcf_iff_strict_sequence ha hj ht).mpr ⟨fun x => y (f x),?_,?_⟩
  · intro x z hx
    exact (w.strict _ _).mpr (K.eventually_mono (K.eventually_and (hd (f x))
      (K.eventually_and (hs (hskip x z hx)) (hy (f z)))) fun _ h =>
        h.1.trans (h.2.1.trans h.2.2))
  intro g
  obtain ⟨x,hx⟩ := hc (Φ g)
  exact ⟨x,(w.strict _ _).mpr (K.eventually_mono (K.eventually_and hx
    (K.eventually_and (hs (hf x)) (hy (f x)))) fun _ h => h.1.trans (h.2.1.trans h.2.2))⟩

end InfinitaryCombinatorics.PCF
