import InfinitaryCombinatorics.PCF.MarginGrid

/-!
# Preserve every inner row lower bound for every extension of the new owner ladder
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u

variable {δ τ ν : Cardinal.{u}} {i : Point δ} {T : Set (Point δ)}
  {e f : ℕ → Point δ} {x : Point δ → ℕ → Point δ} {q : Point δ → Point δ}
  {A B : Point δ → ℕ → Cardinal.{u}}
  {K : Ideal (Point δ)} {P : ℕ → Point δ → Point δ → Prop}

variable {G : Cardinal.{u} → Set (MarginIndex δ)}

theorem MarginInput.test (h : MarginInput T A B x)
    (hG : JechSystem (marginArray A B) G) (hi : i ∈ T)
    (hk : K.IsUltrafilterDual) (he : (innerCutLaw x i).Le K) (n : ℕ) :
    K.Eventually (marginTest B G n i) := by
  let u : Point δ → MarginIndex δ := fun l => Sum.inl (l,n)
  have hm (z) := (mk_ord_toType δ).trans_lt (h.reg z).2
  have ht : HasTrueCofinality (frame (marginArray A B ∘ u) K) (length (B i n)) :=
    h.reads i hi K hk he n
  exact (hk.small_or_compl_small (u ⁻¹' G (B i n))).resolve_left
    (ultra_generator (fun l => (h.reg (u l)).1) (fun l => hm (u l))
      ((hG.generates _).comap u (fun z => (h.reg z).1) (fun _ => hm _)) hk ht)

theorem MarginInput.reflect (h : MarginInput T A B x)
    (hG : JechSystem (marginArray A B) G) (hi : i ∈ T)
    (hc : MarginReturns T (marginTest B G) i) :
    ∃ e, ReturnedMargins T B i e := by
  obtain ⟨L,hL,hf⟩ := exists_ultrafilterDual_ideal_extending _
    (Ideal.finiteSet_isProper (I := ℕ) |>.pushforward (x i))
  obtain ⟨e,y,p⟩ := hc.pairs (h.below i hi)
    (fun l hl => hf _ (h.reaches i hi l hl))
    (hf _ ((Ideal.finiteSet ℕ).eventually_of_forall (fun m => mem_range_self m)))
    hL.1 (h.test hG hi hL hf)
  obtain ⟨q,_,hq,hp⟩ := p.pull
  refine ⟨e,p.increasing,fun m => ⟨p.owners m,p.bounded m⟩,p.tails (h.reaches i hi),?_⟩
  intro K hk he n τ ht
  have hf' : (innerCutLaw x i).Le (K.pushforward q) :=
    fun Z hz => Ideal.pushforward_mono he q Z (hq _ hz)
  have hm (z) := (mk_ord_toType δ).trans_lt (h.reg z).2
  exact hG.margin_le (f := fun l => Sum.inl (l,n)) (g := fun j => Sum.inr (j,n))
    (q := q) (fun z => (h.reg z).1) hm hm hk (he _ (hp n))
    (h.reads i hi _ (hk.pushforward q) hf' n) ht

end InfinitaryCombinatorics.PCF
