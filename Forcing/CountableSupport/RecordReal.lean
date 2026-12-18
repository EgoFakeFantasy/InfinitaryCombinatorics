import RecordWitness
import RecordPrune

/-! The generic record set simultaneously diagonalizes all old groupwise dense families. -/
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

variable (M : Structure.{u}) in
set_predicate Appears_d / appears_m (w H x) in M :=
  ⟪∃ p ∈ H, seen_sat_l(w,p,x)⟫

/-- The set of strict record values is infinite. For each old
family answering every interval request the same real lies
almost inside one of its members. Its definition works in the
terminal model containing the generic filter of this factor. -/
theoremₛ real {N : Structure.{u}} (zfc : N.Models ZFC)
    (hw : M.IsOmega w) (pos : Pruning pairs w A T B R S)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ c, M.mem c a ∧ e c = y)
    {H : N.Domain} (sub : N.MemberSubset H (e A))
    (gen : Generic_d M A T A (fun q => N.mem (e q) H)) :
    ∃ X, InfiniteReal_d N (e w) X ∧ ∀ L, Answers M w L →
      ∃ Y, M.mem Y L ∧ Mathias.Almost N (e w) X (e Y) := by
  let ρ := ((Definable.nilEnv H).push (e w)).push H
  let φ : UnarySchema 2 := { code := closedₛ appears_m (.bound 2) (.bound 1) .newest }
  have read x : φ.denote ρ x ↔ Appears_d N (e w) H x :=
    readₛ appears_sat_l N zfc.1 (ρ.push x) (.bound 2) (.bound 1) .newest
  obtain_dep ⟨X,law⟩ := ZF.separation_exists_d (ZFC.models_zf_l zfc) φ ρ (e w)
  have mem {x y} : N.mem (e x) (e y) ↔ M.mem x y := image_member_l e inj full
  refine ⟨X,⟨fun x hx => ((law x).mp hx).1,?_⟩,?_⟩
  · intro a ha
    obtain ⟨n,hn,rfl⟩ := (full w a).mp ha
    obtain_dep ⟨q,hq,x,hx,nx,saw⟩ := seen_dense Z hw pos gen hn
    exact ⟨e x,(law _).mpr ⟨mem.mpr hx,(read _).mpr
      ⟨e q,hq,(seen_iff Z zfc e inj full).mpr saw⟩⟩,mem.mpr nx⟩
  intro L hit
  obtain_dep ⟨q,hq,Y,hy,n,hn,safe⟩ := catch_dense Z hw pos gen hit
  refine ⟨Y,hy,e n,mem.mpr hn,?_⟩
  intro a ha na
  obtain ⟨x,hx,rfl⟩ := (full w a).mp ((law a).mp ha).1
  obtain_dep ⟨b,hb,saw⟩ := (read _).mp ((law _).mp ha).2
  obtain ⟨p,hp,rfl⟩ := (full A b).mp (sub b hb)
  obtain_dep ⟨t,ht,peak,guide⟩ := (seen_iff Z zfc e inj full).mp saw
  obtain_dep ⟨r,hr,rp,rq⟩ := gen.directed p q hb hq
  obtain ⟨hr',_,into⟩ := (pos.edge r p).mp rp
  have rt := vertex Z hw pos hr' ((tree Z pos hp).1.1 t ht)
    (fun s hs => guide s (into s hs))
  have tq := ((pos.edge r q).mp rq).2.2 t rt
  exact mem.mpr (safe t tq x hx peak fun xn =>
    KP.mem_irrefl_d kp x (((hw.isOrdinal kp).mem hx).transitive n (mem.mp na) x xn))

end GroupwiseTrees
end InfinitaryCombinatorics.CountableSupport
