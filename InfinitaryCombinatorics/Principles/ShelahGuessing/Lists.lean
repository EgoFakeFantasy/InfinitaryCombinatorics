import InfinitaryCombinatorics.Principles.ShelahGuessing.Sections
import InfinitaryCombinatorics.Principles.ShelahGuessing.WeakCover

/-! # Coherent club lists give local guessing

The width calculation uses the set of all order types up to and including
χ as a second parameter at each level. At a trace of a particular club
the original order type is still available.
-/

namespace InfinitaryCombinatorics.ShelahGuessing

open Set Cardinal Ordinal PcfProject
universe u
variable {χ : Cardinal.{u}}

private abbrev Types (χ : Cardinal.{u}) := (Order.succ χ.ord).ToType

private theorem types_card (hk : ℵ₀ ≤ χ) : #(Types χ) = χ := by
  rw [Types,mk_toType,Order.succ_eq_add_one,card_add_one,card_ord,add_one_eq hk]

/-- Every cofinality-ω₁ point on a club has a cofinal subset with all its
countably infinite subsets covered by earlier entries lying below it. -/
theorem CoherentLists.to_W (h : CoherentLists χ) (hχ : ℵ₁ ≤ χ) : W χ := by
  classical
  obtain ⟨F,hF,hC⟩ := h
  have hk := aleph0_lt_aleph_one.le.trans hχ
  choose d hd ho using fun τ : Types χ => exists_ord_cof_eq (Iio τ)
  let R (x : Level χ) := if x ∈ StrictLimitPoints (univ : Set (Level χ)) then
    ⋃ B : F x, range (fun τ : Types χ => selected B.val (d τ)) else ∅
  have hw (x) : #(R x) < Order.succ χ := by
    unfold R
    split
    · rename_i hx
      exact (union_le hk (hF x hx).1 (fun _ => mk_range_le.trans_eq (types_card hk))).trans_lt
        (Order.lt_succ _)
    · simp
  obtain ⟨D,E,hD,hE,hindex⟩ := enumerate_lists (isRegular_succ hk)
    (hk.trans_lt (Order.lt_succ _)) R hw
  refine ⟨D,E,hD,hE,?_⟩
  intro γ hγ hc
  obtain ⟨C,hclub,ht,htrace⟩ := hC γ hc
  have hco : CofinalIn C γ := ⟨hclub.1,hclub.2.1⟩
  have ht' : typeLT C < typeLT (Types χ) :=
    (Order.lt_succ_of_le ht).trans_eq (type_toType _).symm
  obtain ⟨τ,hτ⟩ := typein_surj _ ht'
  have hτc : Order.cof (Iio τ) = ℵ₁ := by
    rw [Order.cof_Iio,hτ,cof_type,← cof_of_trace hco.1 hco.2,hc]
  have hdo : typeLT (d τ) = (ℵ₁ : Cardinal.{u}).ord :=
    (ho τ).trans (congrArg Cardinal.ord hτc)
  have hA := selected_cofinal hco (hd τ) hτ.symm
  refine ⟨_,hA,?_⟩
  intro U hU hsize
  have hcf := aleph0_lt_aleph_one.trans_eq hc.symm
  obtain ⟨b,hb,hbU⟩ := hA.bound hU (hsize.trans_lt hcf)
  obtain ⟨β,hβ,hbβ,hβγ⟩ := acc_between hclub.2.1 hcf hb
  let B := C ∩ Iio β
  have hβ' := strictLimitPoints_mono (subset_univ C) hβ
  have hB : B ∈ F β := htrace β hβγ hβ
  have hBshort : typeLT B < typein LT.lt τ :=
    (type_section (hclub.2.2 β hβγ hβ)).trans_lt
      ((typein_lt_type LT.lt _).trans_eq hτ.symm)
  have hu : U ⊆ selected B (d τ) := by
    rw [show B = C ∩ Iio β from rfl,selected_section]
    exact subset_inter hU (hbU.trans (Iio_subset_Iio hbβ.le))
  have hcount := le_antisymm (selected_countable (hd τ) hdo hBshort)
    (hsize.ge.trans (mk_le_mk_of_subset hu))
  have hm : selected B (d τ) ∈ R β := by
    simp only [R,ite_eq_left hβ']
    exact mem_iUnion.mpr ⟨⟨B,hB⟩,mem_range_self τ⟩
  obtain ⟨i,hi,he⟩ := hindex γ hγ β hβγ _ hm hcount
  refine ⟨i,hi,?_,?_⟩ <;> rw [he]
  · exact selected_subset.trans (inter_subset_right.trans (Iio_subset_Iio hβγ.le))
  · exact hu

theorem CoherentLists.pr (h : CoherentLists χ) (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ) :
    Pr (Order.succ χ) ℵ₁ :=
  (h.to_W hχ).pr hχ hh

theorem pr_of_weakSquare (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ) (hs : WeakSquare χ) :
    Pr (Order.succ χ) ℵ₁ :=
  (CoherentLists.of_weakSquare hs).pr hχ hh

theorem no_lists_of_not_pr (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ)
    (hn : ¬ Pr (Order.succ χ) ℵ₁) : ¬ CoherentLists χ :=
  fun h => hn (h.pr hχ hh)

theorem no_weakSquare_of_not_pr (hχ : ℵ₁ ≤ χ) (hh : H ℵ₁ χ)
    (hn : ¬ Pr (Order.succ χ) ℵ₁) : ¬ WeakSquare χ :=
  fun hs => hn (pr_of_weakSquare hχ hh hs)

end InfinitaryCombinatorics.ShelahGuessing
