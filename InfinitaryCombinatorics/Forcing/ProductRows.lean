import InfinitaryCombinatorics.Forcing.CohenRelative
import InfinitaryCombinatorics.Forcing.CohenLocalization
import InfinitaryCombinatorics.Forcing.SlalomTransfer

/-! Fresh Cohen rows against arbitrary product names. The argument
uses no goodness or bounding assumption on the first factor. -/
namespace InfinitaryCombinatorics.Forcing
open Invariants Invariants.Relational Set Cardinal
universe u

namespace Cohen

variable {P I : Type} [Preorder P] [Nonempty P] {D E : ℕ → Type}

theorem product_few (cc : CCC P) (R : ∀ n, D n → E n → Prop)
    (code : ∀ n, ℕ → D n) (miss : ∀ n b, ∃ a, ¬ R n (code n a) b)
    {w : ∀ n, E n → Completion (P × Poset (I × ℕ))} (hw : PartitionName w) :
    {i | tailValue R (liftName (Product.snd P _).embed (mapName code (row i))) w ≠ ⊥}.Countable := by
  obtain ⟨U,c,read⟩ := (cc.prod_knaster (knaster _)).read_partition hw
  let S := ⋃ q ∈ U, (support q.2 : Set (I × ℕ))
  have cnt : S.Countable := c.biUnion fun q _ => (support q.2).finite_toSet.countable
  apply (cnt.image Prod.fst).mono
  intro i hi
  by_contra out
  apply hi
  refine iSup_eq_bot.mpr fun k => cone_dense.detect ?_
  rintro _ ⟨p,rfl⟩ l
  obtain ⟨n,_,kn,fresh⟩ := fresh_tail p.2 i infinite_univ k
  obtain ⟨b,hb⟩ := hw.possible (cone_pos p) n
  obtain ⟨a,bad⟩ := miss n b
  obtain ⟨q,hq,dec,cmp⟩ := read n b _ hb
  obtain ⟨⟨t,tp,tq⟩,compat⟩ := compatible_pair.mp cmp
  have sub : Supported S (cone q.2) :=
    fun _ h => ⟨q.2,fun _ ha => mem_biUnion hq ha,le_rfl,cone_compat.mp h⟩
  obtain ⟨u,up,uq,digit⟩ := sub.fresh (cone_compat.mpr compat)
    (fun e => out (mem_image_of_mem Prod.fst e)) fresh a
  let r := (t,u)
  have rp : r ≤ p := ⟨tp,up⟩
  have val : cone r ≤ w n b := by
    refine le_trans ?_ dec
    refine le_trans ?_ (Product.rectangle q.1 q.2).le
    exact le_inf ((Product.fst _ _).cone_embed.mpr (cone_mono tq))
      ((Product.snd _ _).cone_embed.mpr uq)
  have hit : cone r ≤ (Product.snd P (Poset (I × ℕ))).embed
      (mapName code (row i) n (code n a)) :=
    (Product.snd _ _).cone_embed.mpr (digit.trans (le_mapName code (row i) n a))
  exact cone_pos r (bot_unique ((le_inf (le_inf hit val)
    ((cone_mono rp).trans (l.trans ((iInf_le _ n).trans ((iInf_le _ kn).trans
      ((iInf_le _ (code n a)).trans ((iInf_le _ b).trans (iInf_le _ bad)))))))).trans
    inf_compl_eq_bot.le))

theorem product_values [∀ n, Countable (E n)] (cc : CCC P)
    {R : ∀ n, D n → E n → Prop} {h : ℕ → ℕ} (fit : Fits R h)
    (grow : ∀ i, ∃ k, ∀ n ≥ k, i < h n) (code : ∀ n, ℕ → D n)
    (miss : ∀ n b, ∃ a, ¬ R n (code n a) b) (big : ℵ₁ ≤ #I) (pow : #I ^ ℵ₀ = #I)
    (count : #(ℕ → Completion (P × Poset (I × ℕ))) ≤ #I) :
    BoundingValue PartitionName PartitionName
      (tailValue (B := Completion (P × Poset (I × ℕ))) R) ℵ₁ ∧
    DominatingValue PartitionName PartitionName
      (tailValue (B := Completion (P × Poset (I × ℕ))) R) #I := by
  let v (i : I) := liftName (Product.snd P _).embed (mapName code (row i))
  have ok (i) : PartitionName (v i) := ((row_name i).map code).liftName _
  have few (w) (hw : PartitionName w) : {i | tailValue R (v i) w ≠ ⊥}.Countable :=
    product_few cc R code miss hw
  exact ⟨tail_unbounded_family fit grow v ok few big,
    tail_dominating_of_family fit grow v ok few big pow count⟩

end Cohen


end InfinitaryCombinatorics.Forcing
