import SplitIndex
import SplitMaster
import TraceExtension

/-! Transferring a table calculation to the full split master property. -/
namespace InfinitaryCombinatorics.CountableSupport

open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : SetTheory.Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)

namespace RowQuotient

open YesMetaZFC.SetTheory.Internal

variable {ω α β γ δ b B R C S D V A T P H K J Q L χ I N X Y W F E v w p q r s t
  a i j k n m f g h d u' y z : M.Domain}
variable {U : M.Domain → Prop}
local_alias "later" => extension_l M zf B R B U

/-- A common supply of normalized real names at one row. -/
def ReadsHull (ω b B R N P : M.Domain) : Prop :=
  ∀ m, Mstr_d M B R B N m → ∀ U, Generic_d M B R B U → U m →
    let E := extension_l M zf B R B U
    ∀ e : M.Domain → E.Domain, (∀ a c, Check_d M b a c → Qval_d M B R B U c (e a)) →
      (∀ a z, z ∈ e a ↔ ∃ x, M.mem x a ∧ e x = z) → Function.Injective e →
      ∀ Y, Ng_mem_d M B R B U N Y → InfiniteReal_d E (e ω) Y →
        ∃ H, M.mem H P ∧ M.mem H N ∧ OpenRows_d M ω B R H ∧
          ∀ n, M.mem n ω → (e n ∈ Y ↔ ∃ r, U r ∧ RowHit_d M H b n r)

/-- A sufficient test for the semantic split master. The two bits
can come from different conditions in the filter. -/
def CoversDigits (M : Structure.{u}) (ω b H X : M.Domain) (U : M.Domain → Prop) : Prop :=
  ∀ i, M.mem i ω →
    (∃ n, M.mem n ω ∧ M.mem i n ∧ M.mem n X ∧ ∃ r, U r ∧ RowHit_d M H b n r) ∧
    (∃ n, M.mem n ω ∧ M.mem i n ∧ ¬ M.mem n X ∧ ∃ r, U r ∧ RowHit_d M H b n r)

theoremₛ split_by_readings (row : Row_stage_d M α B R b) (read : ReadsHull Z ω b B R N P)
    (master : Mstr_d M B R B N m) (gen : Generic_d M B R B U) (gm : U m)
    (hits : ∀ H, M.mem H P → M.mem H N → OpenRows_d M ω B R H → CoversDigits M ω b H X U) :
    SplitsLift Z ω b B R N X U := by
  intro e chk Y yn big
  obtain_dep ⟨g,val,full,inj⟩ := check_map_l row.order zf gen
    (gen.upward m b gm row.base (row.top m master.1))
  have eq : g = e := by
    funext a
    obtain_dep ⟨t,c,_⟩ := zf_check_l M zf row.base a
    exact qval_unique_l (val a t c) (chk a t c)
  subst g
  obtain_dep ⟨H,hp,hn,rich,law⟩ := read m master U gen gm e chk full inj Y yn big
  have mem {x y} : e x ∈ e y ↔ M.mem x y := image_member_l e inj full
  intro k hk
  obtain ⟨i,hi,rfl⟩ := (full ω k).mp hk
  obtain_dep ⟨⟨a,ha,ia,ax,left⟩,c,hc,ic,cx,right⟩ := hits H hp hn rich i hi
  exact ⟨⟨e a,(law a ha).mpr left,mem.mpr ia,mem.mpr ax⟩,
    e c,(law c hc).mpr right,mem.mpr ic,fun h => cx (mem.mp h)⟩

variable (M : Structure.{u}) in
set_predicate IndexRequest_d / indexRequest_m (ω P y Q) in M :=
  ⟪∀ D V, kpair_sat_l(y,D,V) → tableSet_sat_l(ω,D,V,P,Q)⟫

theoremₛ table_selector (ω P K : M.Domain) :
    ∃ f, Selects pairs K f (IndexRequest_d M ω P) := by
  let ρ := ((Definable.nilEnv ω).push ω).push P
  let φ : BinarySchema 2 := {
    code := closedₛ indexRequest_m (.bound 3) (.bound 2) (.bound 1) .newest }
  have rel y Q : φ.denote ρ y Q ↔ IndexRequest_d M ω P y Q :=
    readₛ indexRequest_sat_l M Z.1 ((ρ.push y).push Q)
      (.bound 3) (.bound 2) (.bound 1) .newest
  apply select_class Z φ ρ _ rel
  intro y _
  by_cases some : ∃ D V, KPair_d M y D V
  · obtain_dep ⟨D,V,pair⟩ := some
    obtainₛ Q,cut := ⟪H ∈ P | openRows_sat_l(ω,D,V,H)⟫
    refine ⟨Q,?_⟩
    intro A T key
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair key
    exact cut
  exact ⟨ω,fun D V key => (some ⟨D,V,key⟩).elim⟩

theoremₛ read_row (hull : Hsub_d pairs ω χ I N) (closed : PairClosed M K)
    (sel : Chooser Z readerSchema K b f) (fn : M.mem f N)
    (index : Selects pairs K g (IndexRequest_d M ω P)) (gn : M.mem g N)
    (room : ∀ Q, M.MemberSubset Q P → M.mem Q K)
    (row : Row_stage_d M α B R b)
    (bn : Inside M K N B) (rn : Inside M K N R) (wn : Inside M K N ω)
    (jn : Inside M K N b) (hj : M.mem b ω)
    (prod : M.IsCartesianProduct pairs W ω ω) (prod' : M.IsCartesianProduct pairs L W A)
    (sub : M.MemberSubset B A) (power : M.IsPowerSetOf P L) (trace : Traced M N b P)
    (lift : Hlift_d M ω δ F T b χ I N w v)
    (ad : M.mem α δ) (an : M.mem α N) (hb : Entry_d M α B F) (hr : Entry_d M α R T) :
    ReadsHull Z ω b B R N P := by
  obtain_dep ⟨y,pair⟩ := (pairs).total B R
  have key := Inside.pair Z hull closed bn rn pair
  obtain_dep ⟨Q,qn,set⟩ := Selects.lookup Z index hull gn key.2 key.1
  have law := set B R pair
  have inside : Inside M K N Q := ⟨room Q (fun H h => ((law H).mp h).1),qn⟩
  intro m master U gen gm
  intro Ext e chk full inj Y yn big
  obtain_dep ⟨L',N',inner,ng⟩ := lifted_trace Z row gen master gm lift ad an hb hr e chk
  exact hull_table Z hull closed sel fn row gen master gm bn rn wn jn hj inside
    prod prod' sub power trace law e chk full inj inner ng yn big

end RowQuotient
end InfinitaryCombinatorics.CountableSupport
