import RecordTrace
import GroupwiseLaws

/-! The groupwise diagonal gives both the lower bound and the exact continuum. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)


namespace GroupwiseTrees
open YesMetaZFC.SetTheory.Descriptive YesMetaZFC.SetTheory.Combinatorics
open Characteristics.Groupwise
variable {w A T B R S p q r x y t s v u n a b i k m f g H D E J X Y L j z P F Q C W κ γ δ α : M.Domain}

/-- Index an arbitrary family by k. The extra indices, if any,
ask only for whole blocks and impose no membership requirement. -/
theoremₛ index (hw : M.IsOmega w)
    (dense : ∀ D, M.mem D F → Dense_d pairs w D)
    (cap : M.CardinalLessOrEqual pairs F k) :
    ∃ A, Sections_d M w k A ∧ ∀ D, M.mem D F → ∃ i, M.mem i k ∧
      ∀ Y, Entry_d M i Y A → M.mem Y D := by
  obtain_dep ⟨g,inj⟩ := cap
  obtainₛ P,power := ⟪𝒫(w)⟫
  obtainₛ L,prod := ⟪k × P⟫ using pairs
  obtainₛ A,mem := ⟪z ∈ L | ∃ i Y, kpair_sat_l(z,i,Y) ∧
    ∀ D ∈ F, entry_sat_l(D,i,g) → Y ∈ D⟫
  have add i (hi : M.mem i k) Y (inf : InfiniteReal_d M w Y)
      (ok : ∀ D, M.mem D F → Entry_d M D i g → M.mem Y D) : Entry_d M i Y A := by
    obtain_dep ⟨z,key⟩ := (pairs).total i Y
    exact ⟨z,key,(mem z).mpr ⟨(prod z).mpr ⟨i,hi,Y,(power Y).mpr inf.1,key⟩,i,Y,key,ok⟩⟩
  refine ⟨A,?_,?_⟩
  · intro i hi X inf
    by_cases use : ∃ D, M.mem D F ∧ Entry_d M D i g
    · obtain_dep ⟨D,hd,di⟩ := use
      obtain_dep ⟨Y,hy,hit⟩ := (dense D hd).2.2 X ((Characteristics.Cone.infinite Z hw).mpr inf)
      have big := (Characteristics.Cone.infinite Z hw).mp ((dense D hd).1 Y hy)
      exact ⟨Y,big,add i hi Y big (fun E _ ei => inj.2 D E i di ei ▸ hy),hit⟩
    have big := Stem.infinite_omega hw
    refine ⟨w,big,add i hi w big (fun D hd di => (use ⟨D,hd,di⟩).elim),fun n hn => ?_⟩
    obtain_dep ⟨a,ha,na⟩ := inf.2 n hn
    obtain_dep ⟨b,hb,ab⟩ := inf.2 a (inf.1 a ha)
    exact ⟨a,ha,b,hb,na,ab,fun t tb _ => (hw.isOrdinal kp).transitive b (inf.1 b hb) t tb⟩
  intro D hd
  obtain_dep ⟨i,hi,di⟩ := inj.1.2.2 D hd
  refine ⟨i,hi,?_⟩
  rintro Y ⟨z,key,ha⟩
  obtain_dep ⟨_,j,X,key',law⟩ := (mem z).mp ha
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M key key'
  exact law D hd di

theoremₛ no_small (hw : M.IsOmega w) (all : Diagonal_d M w k)
    (cap : M.CardinalLessOrEqual pairs F k) : ¬ Witness_d pairs w F := by
  rintro ⟨dense,no⟩
  obtain_dep ⟨A,ok,back⟩ := index Z hw dense cap
  obtain_dep ⟨X,inf,meet⟩ := all A ok
  have big := (Characteristics.Cone.infinite Z hw).mpr inf
  apply no
  refine ⟨X,big,fun D hd => ?_⟩
  obtain_dep ⟨i,hi,read⟩ := back D hd
  obtain_dep ⟨Y,iy,n,hn,past⟩ := meet i hi
  obtain_dep ⟨m,sm,hm⟩ := hw.1.2 n hn
  apply (dense D hd).2.1 Y (read Y iy) X big
  refine (fe_subset_tail_l pairs zf hw inf.1).mpr ⟨m,hm,fun x hx xm => past x hx ?_⟩
  rcases (hw.isOrdinal kp).wellOrder.linear.compare x (inf.1 x hx) n hn with e | lt | gt
  · exact (xm ((sm x).mpr (.inr e))).elim
  · exact (xm ((sm x).mpr (.inl lt))).elim
  exact gt

/-- The diagonal gives a lower bound on the continuum as well.
Only the upper bound and the Hartogs computation are inputs. -/
theoremₛ exact_value (hw : M.IsOmega w) (power : M.IsPowerSetOf P w)
    (two : M.IsHartogsNumber pairs γ k) (upper : M.CardinalLessOrEqual pairs P γ)
    (all : Diagonal_d M w k) : M.IsCardinalOf pairs γ P ∧ GAt_d pairs w γ := by
  obtain_dep ⟨N,space⟩ := ZF.exists_functionSpace zf pairs w w
  obtain_dep ⟨g,ga⟩ := Characteristics.Groupwise.existence Z hw power space
  obtain_dep ⟨c,cont⟩ := ZFC.cardinal_rep_l pairs Z P
  obtain_dep ⟨f,hf⟩ := cont.2
  obtain_dep ⟨u,hu⟩ := upper
  have le := cont.1.eq_or_mem_of_cardinalLessOrEqual zf pairs (two.isCardinal zf pairs)
    (ZF.exists_compositionInjection zf pairs hf.1 hu)
  have gc := g_le_continuum Z hw power cont ga
  have notlt (lt : M.mem g γ) : False := by
    obtain_dep ⟨F,⟨i,hi⟩,bad⟩ := ga.2.1
    obtain_dep ⟨j,hj⟩ := (two.2 g ga.1.1).mp lt
    exact no_small Z hw all (ZF.exists_compositionInjection zf pairs hi hj) bad
  rcases le with eq | lt
  · subst c
    rcases gc with eq | lt
    · exact ⟨cont,eq ▸ ga⟩
    exact (notlt lt).elim
  exact (notlt (ev_ord_le_lt_l two.1 gc.symm lt)).elim

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
