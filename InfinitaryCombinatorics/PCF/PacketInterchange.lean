import InfinitaryCombinatorics.PCF.FinitePacketMap

/-!
# Recovering the original horizontal cofinality after column choices

The ideal at a site can vary with the site. No reversal of the order
of the two ideal quantifiers is made here.
-/

namespace InfinitaryCombinatorics.PCF
open Cardinal Set PcfProject
universe u
variable {I : Type u} {k : I → Cardinal.{u}} {τ : Cardinal.{u}}
  {C : Set I} {B : Cardinal.{u} → Set (I × ℕ)}
  {F : ℕ → Set I} {p : I → ℕ → I} {U : Ideal I}

/-- Choose any free ultrafilter separately at every site. Compute the
true cofinality of the selected vertical product (in its original
ambient array), then take the product of the resulting labels modulo
the *original* horizontal ultrafilter. The result is still τ. -/
theorem FinitePacketMap.interchange (h : FinitePacketMap k C τ B F p)
    (hk : ∀ i, ℵ₀ ≤ k i) (hp : ∀ i, #I < k i)
    (hw : ∀ i, pseudopower (omegaStep (k i)) = Order.succ (omegaStep (k i)))
    (hB : JechSystem (rowArray k) B) (hu : U.IsUltrafilterDual) (hc : U.Eventually C)
    (ht : HasTrueCofinality (frame (fun i => Order.succ (omegaStep (k i))) U) (length τ))
    (D : I → Ideal ℕ) (hd : ∀ i, (D i).IsUltrafilterDual)
    (he : ∀ i m, (D i).Eventually fun n => m ≤ n) :
    ∃ b : I → Cardinal.{u}, (∀ i, (b i).IsRegular) ∧
      (∀ i, HasTrueCofinality (frame (rowArray k)
        ((D i).pushforward (packetCoord p i))) (length (b i))) ∧
      (U.Eventually fun i => Order.succ (omegaStep (k i)) ≤ b i ∧ b i ≤ τ) ∧
      HasTrueCofinality (frame b U) (length τ) := by
  classical
  let V (i) := (D i).pushforward (packetCoord p i)
  have hv (i) : (V i).IsUltrafilterDual := (hd i).pushforward _
  have hr := rowArray_regular hk
  have hpr := rowArray_progressive hk hp
  choose b hb hs using fun i => ultra_tcf_indexed hr (hv i)
  refine ⟨b,hb,hs,?_,?_⟩
  · apply U.eventually_mono (h.eventually hk hp hB hu hc ht)
    rintro i ⟨m,hm⟩
    have hg := ((hv i).small_or_compl_small (B (b i))).resolve_left
      (ultra_generator hr hpr (hB.generates _) (hv i) (hs i))
    have hmem : OnSupport (rowArray k) (B (b i)) (Order.succ (omegaStep (k i))) := by
      apply omegaStep_support (hk i) hr (hw i) (r := fun n => (i,n+1)) (fun _ => rfl)
      intro t
      by_contra hn
      have he' : (D i).Eventually (fun n => packetCoord p i n ∈ B (b i)) := hg
      apply (hd i).1.not_eventually_of_forall_not _ ((D i).eventually_and (he i (max m t)) he')
      rintro n ⟨hl,hv'⟩
      exact hn ⟨n,(le_max_right _ _).trans hl,
        hB.transitive _ _ hv' (hm _ ((le_max_left _ _).trans hl)).2.2⟩
    have he' : (V i).Eventually (B τ) :=
      (D i).eventually_mono (he i m) fun n hn => (hm n hn).2.1
    exact ⟨Order.lt_succ_iff.mp ((below_iff_onSupport hr).mp
      (hB.generates _).small _ hmem),Order.lt_succ_iff.mp
      ((cofBelow_iff _ (hs i) _).mp ((hB.generates τ).small _ (hv i)
        (fun hn => ((hv i).small_iff_not_eventually _).mp hn he')))⟩
  let H : I → Set ℕ := fun _ => univ
  have hh : U.Eventually (fun i => IsCofinal (H i)) :=
    U.eventually_of_forall fun _ n => ⟨n,mem_univ _,le_rfl⟩
  obtain ⟨_,_,ht',hs'⟩ := h.tcf hk hp hw hB hu hc ht hh
  have hle : (rowTailIdeal U (packetCoord p) H).Le (U.fubini V) := by
    intro Z hZ
    change U.Eventually (fun i => ((OrdinalProduct.onSet (H i)).pushforward
      (packetCoord p i)).Small Z) at hZ
    apply U.eventually_mono hZ
    intro i hi
    have hh' : (OrdinalProduct.onSet (H i)).Eventually
        (fun n => ¬ Z (packetCoord p i n)) :=
      (OrdinalProduct.onSet (H i)).subset_small hi fun _ hn => not_not.mp hn
    obtain ⟨m,hm⟩ := OrdinalProduct.onSet_eventually_iff.mp hh'
    exact (D i).subset_small (he i m) fun n hn hl => hm n hl (mem_univ _) hn
  obtain ⟨s⟩ := strict_scale_of_tcf hr hs' ht'
  have hf := tcf_of_scale _ ht' ((s.withLargerIdeal _ hle).toScale (hu.fubini V hv).1)
  obtain ⟨ν,_,htν⟩ := ultra_tcf_indexed hb hu
  have hi (x) : #I < rowArray k x := by
    have hle' : #I ≤ #(I × ℕ) := mk_le_of_injective
      (show Function.Injective (fun i : I => (i,(0 : ℕ))) from fun _ _ e => congrArg Prod.fst e)
    exact hle'.trans_lt (hpr x)
  have hx : ν = τ := unique_tcf _ (fubini_tcf hr hi V hv hs hu htν) hf
  exact hx ▸ htν

end InfinitaryCombinatorics.PCF
