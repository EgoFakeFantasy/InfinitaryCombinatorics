import SquareRank

/-! # Transport of square sequences

The domain of `ShortSystem` is exactly the nonzero limit ordinals.
The upstream predicate allows further entries. We restrict the graph
when reading it back, retaining the actual clubs and their traces. -/

noncomputable section
namespace InfinitaryCombinatorics.Jensen.Square
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Definitional.Project YesMetaZFC.SetTheory.Ideal
open Thinning InfinitaryCombinatorics.Jensen.System Width

universe u v
variable {M : Structure.{u}}
variable {ω κ θ S F : M.Domain}

def Holds (κ θ : M.Domain) : Prop := ∃ S, Limits θ S ∧ ∃ F, ShortSystem κ θ S F

theoremₛ square_sat (Z : M.Models ZF) {n} (ρ : Env M n) (k t : Term n) :
    Formula.satisfies ρ (square_m k t) ↔ Holds (k.eval ρ) (t.eval ρ) := by
  simp only [square_m,Holds,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    limits_sat,system_sat Z.1,Definitional.Term.eval_weaken]
  rfl

theoremₛ to_ranked (Z : M.Models ZF) (ko : M.IsOrdinal κ) (ho : M.IsOrdinal θ)
    (lim : Limits θ S) (sq : ShortSystem κ θ S F) :
    Oc_card_square_d (pairs Z) κ θ F := by
  obtain ⟨_,_,fn,rows⟩ := sq
  refine ⟨(fn0_function_l (ZF.modelsKP Z) fn).1,?_,?_,?_⟩
  · intro b bt bl
    obtain ⟨C,_,bc⟩ := fn.2.1 b ((lim b).mpr ((limit_iff ho bt).mpr bl))
    exact ⟨C,bc⟩
  · intro b C bc
    obtain ⟨club,short,_⟩ := rows b C bc
    have bt := ((lim b).mp (fn.bound_l bc).1).1
    exact ⟨club_iff.mp club,(short_iff_rank Z ko (ho.mem bt) club.1).mp short⟩
  · intro b _ C bc a ab acc
    obtain ⟨h,trace⟩ := (rows b C bc).2.2 a ((acc_iff ab).mpr acc)
    obtain ⟨D,_,ad⟩ := fn.2.1 a h
    exact ⟨D,ad,trace D ad⟩

theoremₛ from_ranked (Z : M.Models ZF) (ho : M.IsOrdinal θ)
    (sq : Oc_card_square_d (pairs Z) κ θ F) (lim : Limits θ S) :
    ∃ G, ShortSystem κ θ S G ∧ ∀ b C, Rd_entry_d b C G ↔ M.mem b S ∧ Rd_entry_d b C F := by
  obtain ⟨G,graph,cut⟩ := ZF.exists_restriction Z (pairs Z) F S
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z θ
  have bt {b} (bs : M.mem b S) := ((lim b).mp bs).1
  have fn : M.IsSetFunctionFromTo (pairs Z) G S P := by
    have get b (bs : M.mem b S) := sq.2.1 b (bt bs) ((limit_iff ho (bt bs)).mp ((lim b).mp bs))
    refine ⟨⟨graph,fun a b c ab ac => sq.1.2 a b c ((cut a b).mp ab).2 ((cut a c).mp ac).2⟩,
      fun b => ⟨fun bs => (get b bs).imp fun C h => (cut b C).mpr ⟨bs,h⟩,
        fun ⟨C,bc⟩ => ((cut b C).mp bc).1⟩,?_⟩
    intro b bs
    obtain ⟨C,bc⟩ := get b bs
    have sub := (sq.2.2.1 b C bc).1.1.1
    exact ⟨C,(pow C).mpr fun x hx => ho.transitive b (bt bs) x (sub x hx),(cut b C).mpr ⟨bs,bc⟩⟩
  refine ⟨G,⟨P,pow,fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,cut⟩
  intro b C bc
  obtain ⟨bs,fc⟩ := (cut b C).mp bc
  obtain ⟨club,_,_,le,rank⟩ := sq.2.2.1 b C fc
  refine ⟨club_iff.mpr club,short_of_rank Z le rank,?_⟩
  intro a acc
  have at' := ho.transitive b (bt bs) a acc.1
  have al : M.IsLimitOrdinal a :=
    ⟨ho.mem at',acc.2.1,fun x hx => (acc.2.2 x hx).imp fun _ h => ⟨h.1,h.2.2⟩⟩
  refine ⟨(lim a).mpr ((limit_iff ho at').mpr al),?_⟩
  intro D ad
  obtain ⟨E,ae,cutE⟩ := sq.2.2.2 b (bt bs) C fc a acc.1 ((acc_iff acc.1).mp acc)
  exact sq.1.2 a E D ae ((cut a D).mp ad).2 ▸ cutE

theoremₛ holds_iff_ranked (Z : M.Models ZF) (ko : M.IsOrdinal κ) (ho : M.IsOrdinal θ) :
    Holds κ θ ↔ ∃ F, Oc_card_square_d (pairs Z) κ θ F := by
  constructor
  · rintro ⟨_,lim,F,sq⟩
    exact ⟨F,to_ranked Z ko ho lim sq⟩
  · rintro ⟨_,sq⟩
    obtain ⟨S,lim⟩ := limits Z θ ho
    obtain ⟨G,hg,_⟩ := from_ranked Z ho sq lim
    exact ⟨S,lim,G,hg⟩

/-- Transfer the clubs at their given ordinals. The ambient model may
compute successors differently, so no cardinal comparison is transported. -/
theoremₛ transfer {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ko : M.IsOrdinal κ) (ho : M.IsOrdinal θ) (sq : Holds κ θ) :
    Holds (e κ) (e θ) := by
  let K := ZF.modelsKP Z
  let L := ZF.modelsKP W
  obtain ⟨F,hf⟩ := (holds_iff_ranked Z ko ho).mp sq
  exact (holds_iff_ranked W ((KP.kp_ord_image_l K L e inj full).mp ko)
    ((KP.kp_ord_image_l K L e inj full).mp ho)).mpr
    ⟨e F,oc_card_square_transfer_l K L e inj full hf⟩

theoremₛ no_thread (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (ki : M.IsInfiniteCardinal (pairs (ZFC.models_zf_l Z)) ω κ)
    (sc : M.IsCardinalSuccessor (pairs (ZFC.models_zf_l Z)) θ κ)
    (lim : Limits θ S) (sq : ShortSystem κ θ S F) (D : M.Domain) :
    ¬ Oc_square_thread_d (pairs (ZFC.models_zf_l Z)) θ F D := by
  have h := to_ranked (ZFC.models_zf_l Z) ki.1.1 sc.1.1 lim sq
  exact oc_card_square_no_thread_l _ Z hw ki sc fun b C bc => (h.2.2.1 b C bc).2

end InfinitaryCombinatorics.Jensen.Square
