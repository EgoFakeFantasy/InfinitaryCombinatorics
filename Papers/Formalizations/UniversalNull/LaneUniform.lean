import Formalizations.UniversalNull.LaneWindow

/-! Uniformity on the interleaved real. First bound a single output
address and then combine the bounds for an internally finite set. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
open InfinitaryCombinatorics.CountableSupport
open InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}

variable {A B C E F G H I J K L S U W Y v u z : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs

open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
variable {N O e o : M.Domain}


open InfinitaryCombinatorics.Formalizations.UniversalNull.RandomInput
variable {a' b' x' y' i' j' u' v' : M.Domain}
variable (hw : M.IsOmega w) (py : pow P w) (prod : M.IsCartesianProduct pairs X w P)
    (hN : M.mem N w) (pieces : Pieces_d pairs w P X N f)
variable (grid : Bits_d M w C J o e)
variable (fin : Finite_d pairs w C)
variable (op : Operates_d pairs w P C J o e N f h)
include hw py hN pieces grid fin op

variable (M : Structure.{u}) in
set_predicate ReadsAt_d / readsAt_m (h k m) in M :=
  ⟪∀ u v u' v', entry_sat_l(u,v,h) → entry_sat_l(u',v',h) →
    CantorMass.agree_sat_l(m,u,u') → (k ∈ v ↔ k ∈ v')⟫

theoremₛ reads_at (hk : M.mem k w) : ∃ m, M.mem m w ∧ ReadsAt_d M h k m := by
  by_cases yes : Slot_d M w C J o e k
  · obtain_dep ⟨c,hc,i,hi,bit⟩ := yes
    obtain_dep ⟨n,s,hn⟩ := hw.1.2 i hi
    obtain_dep ⟨l,hl,mod⟩ := stream_modulus Z hw py hN pieces hn
    obtain_dep ⟨m,hm,bound⟩ := address_bound Z hw grid fin hl
    refine ⟨m,hm,?_⟩
    intro u v u' v' uv uv' eq
    obtain_dep ⟨a,x,ta⟩ := tapes Z py grid hc u
    obtain_dep ⟨a',x',ta'⟩ := tapes Z py grid hc u'
    obtain_dep ⟨b,y,tb⟩ := tapes Z py grid hc v
    obtain_dep ⟨b',y',tb'⟩ := tapes Z py grid hc v'
    obtain ⟨aa,xx⟩ := read_prefix Z hw grid hl bound hc ta ta' eq
    obtain ⟨bb,yy⟩ := mod a x b y a' x' b' y' ta.2.1 tb.1 ta'.2.1 tb'.1
      ((op.2 u v uv).2 c hc a x b y ta tb) ((op.2 u' v' uv').2 c hc a' x' b' y' ta' tb') aa xx
    rcases bit with key | data
    · exact (tb.2.2.1 i hi k key).trans ((bb i s.predecessor_mem).trans (tb'.2.2.1 i hi k key).symm)
    exact (tb.2.2.2 i hi k data).trans ((yy i s.predecessor_mem).trans (tb'.2.2.2 i hi k data).symm)
  obtain_dep ⟨m,s,hm⟩ := hw.1.2 k hk
  refine ⟨m,hm,?_⟩
  intro u v u' v' uv uv' eq
  exact ((op.2 u v uv).1 k hk yes).symm.trans ((eq k s.predecessor_mem).trans
    ((op.2 u' v' uv').1 k hk yes))

omit py hN pieces grid fin op in
include Z in
theoremₛ reads_uniform (localRead : ∀ k, M.mem k w → ∃ m, M.mem m w ∧ ReadsAt_d M h k m) :
    RandomInput.Uniform_d M w h := by
  intro n hn
  let η := (Definable.nilEnv h).push h
  let φ : BinarySchema 1 := {
    code := closedₛ readsAt_m (.bound 2) (.bound 1) .newest }
  have spec k l : φ.denote η k l ↔ ReadsAt_d M h k l :=
    readₛ readsAt_sat_l M Z.1 ((η.push k).push l) (.bound 2) (.bound 1) .newest
  have wo := hw.isOrdinal kp
  obtain_dep ⟨m,hm,bound⟩ := finite_threshold Z hw ⟨n,hn,CantorMass.refl Z n⟩ φ η (by
    intro k hk
    obtain_dep ⟨l,hl,law⟩ := localRead k (wo.transitive n hn k hk)
    exact ⟨l,hl,(spec k l).mpr law⟩)
  refine ⟨m,hm,?_⟩
  intro u v u' v' uv uv' eq k hk
  obtain_dep ⟨l,_,lm,law⟩ := bound k hk
  exact (spec k l).mp law u v u' v' uv uv' (trim ((wo.mem hm).transitive.memberSubset lm) eq)

theoremₛ operation_uniform : RandomInput.Uniform_d M w h :=
  reads_uniform Z hw (fun _ hk => reads_at Z hw py hN pieces grid fin op hk)

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
