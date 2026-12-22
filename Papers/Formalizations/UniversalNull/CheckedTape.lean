import Formalizations.UniversalNull.TensorBook

/-! The indexing remains exhaustive in extensions, and closing the
graph of the simultaneous action commutes with reading each input. -/
noncomputable section
namespace InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
open YesMetaZFC YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.Model.Forcing.Internal YesMetaZFC.SetTheory.Internal
open InfinitaryCombinatorics.CountableSupport InfinitaryCombinatorics.CountableSupport.CantorMass
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local_alias "zf" => ZFC.models_zf_l Z
local_alias "pairs" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP zf))
local_alias "ent" => Entry_d M
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l Z)
local_alias "fn" => M.IsSetFunctionFromTo pairs
variable {w P X T R b D V k l m n i j p q r f g h x y a c d s t : M.Domain}
variable {I U J F G H K A S z B E Y W L Q : M.Domain}
variable {N O C e o u v : M.Domain}
local_alias "plus" => M.IsOrdinalAddition pairs
local_alias "pow" => M.IsPowerSetOf
local_alias "card" => M.CardinalLessOrEqual pairs
variable {α β γ δ : M.Domain}
local_alias "prod" => M.IsCartesianProduct pairs
local_alias "fin" => Finite_d pairs w
open InfinitaryCombinatorics.Formalizations.UniversalNull.Forest
open InfinitaryCombinatorics.Formalizations.UniversalNull.Support
open RandomInput Insertion
variable {f₁ f₂ f₃ g₁ g₂ g₃ H₁ H₂ H₃ h₁ h₂ h₃ u₁ u₂ u₃ π ψ : M.Domain}
variable {a₀ a₁ c₀ c₁ k₀ k₁ i₀ i₁ n₀ n₁ x₀ x₁ y₀ y₁ : M.Domain}
variable {N₀ : Structure.{u}} (Z' : N₀.Models ZFC) (ι : M.Domain → N₀.Domain)
    (inj : Function.Injective ι)
    (all : ∀ q v, N₀.mem v (ι q) ↔ ∃ x, M.mem x q ∧ ι x = v)
local_alias "edge" => image_entry_iff_l ι inj all (KP.exists_pair kp) Z'.1
local_alias "mem" => image_member_l ι inj all
variable (hw : M.IsOmega w) (py : pow P w)
variable (fe : Finite_d pairs w E) (index : TapeIndex_d M w E J)
include Z Z' inj all

theoremₛ check_bit (bit : Bit_d M J c i w k) : Bit_d N₀ (ι J) (ι c) (ι i) (ι w) (ι k) := by
  obtain_dep ⟨r,⟨v,rv,vi⟩,rk⟩ := bit
  exact ⟨ι r,⟨ι v,image_kpair_l ι all rv,image_kpair_l ι all vi⟩,(edge r k J).mp rk⟩

theoremₛ pull_bit {c' i' k' : N₀.Domain} (bit : Bit_d N₀ (ι J) c' i' (ι w) k') :
    ∃ c i k, Bit_d M J c i w k ∧ ι c = c' ∧ ι i = i' ∧ ι k = k' := by
  obtain_dep ⟨r',⟨v',rv,vi⟩,rk⟩ := bit
  obtain_dep ⟨r,k,orig,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all rk
  obtain_dep ⟨c,v,rv0,rfl,rfl⟩ := image_kpair_pull_l kp Z'.1 ι inj all rv
  obtain_dep ⟨i,m,vi0,rfl,eq⟩ := image_kpair_pull_l kp Z'.1 ι inj all vi
  have eq' := inj eq
  subst m
  exact ⟨c,i,k,⟨r,⟨v,rv0,vi0⟩,orig⟩,rfl,rfl,rfl⟩

include index in
theoremₛ check_index : TapeIndex_d N₀ (ι w) (ι E) (ι J) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro c' hc' i' hi'
    obtain_dep ⟨c,hc,rfl⟩ := (all E c').mp hc'
    obtain_dep ⟨i,hi,rfl⟩ := (all w i').mp hi'
    obtain_dep ⟨k,hk,bit⟩ := index.1 c hc i hi
    exact ⟨ι k,(mem).mpr hk,check_bit Z Z' ι inj all bit⟩
  · intro c' i' j' k' a b
    obtain_dep ⟨c,i,j,cj,rfl,rfl,rfl⟩ := pull_bit Z Z' ι inj all a
    obtain_dep ⟨d,l,k,dk,dc,li,rfl⟩ := pull_bit Z Z' ι inj all b
    have ec := inj dc
    have ei := inj li
    subst d l
    exact congrArg ι (index.2.1 c i j k cj dk)
  · intro c' i' d' j' k' a b
    obtain_dep ⟨c,i,k,ck,rfl,rfl,rfl⟩ := pull_bit Z Z' ι inj all a
    obtain_dep ⟨d,j,l,dl,rfl,rfl,lk⟩ := pull_bit Z Z' ι inj all b
    have e := inj lk
    subst l
    obtain ⟨rfl,rfl⟩ := index.2.2.1 c i d j k ck dl
    exact ⟨rfl,rfl⟩
  intro k' hk'
  obtain_dep ⟨k,hk,rfl⟩ := (all w k').mp hk'
  obtain_dep ⟨c,hc,i,hi,bit⟩ := index.2.2.2 k hk
  exact ⟨ι c,(mem).mpr hc,ι i,(mem).mpr hi,check_bit Z Z' ι inj all bit⟩

include hw index in
theoremₛ track_approx (hc : M.mem c E) (hm : M.mem m w)
    (bound : ∀ c, M.mem c E → ∀ i, M.mem i m → ∀ j, Bit_d M J c i w j → M.mem j n)
    {u' x' : N₀.Domain} (ta : Tape_d M w J c w u x)
    (tb : Tape_d N₀ (ι w) (ι J) (ι c) (ι w) u' x') (ag : Agree_d N₀ (ι n) u' (ι u)) :
    Agree_d N₀ (ι m) x' (ι x) := by
  intro i' hi'
  obtain_dep ⟨i,hi,rfl⟩ := (all m i').mp hi'
  have iw := (hw.isOrdinal kp).transitive m hm i hi
  obtain_dep ⟨k,_,bit⟩ := index.1 c hc i iw
  rw [← tb _ ((mem).mpr iw) _ (check_bit Z Z' ι inj all bit),ag _ ((mem).mpr (bound c hc i hi k bit))]
  exact (mem).trans ((ta i iw k bit).trans (mem).symm)

include hw py fe index in
theoremₛ tensor_extension (act : Tensor_d pairs w P E J f h)
    {P' h' : N₀.Domain} (ext : Extends_d N₀ (ι w) P' (ι h) h')
    {u' v' x' y' : N₀.Domain} (uv : Entry_d N₀ u' v' h') (hc : M.mem c E)
    (tx : Tape_d N₀ (ι w) (ι J) (ι c) (ι w) u' x')
    (ty : Tape_d N₀ (ι w) (ι J) (ι c) (ι w) v' y') :
    GraphClosure_d N₀ (ι w) (ι f) x' y' := by
  intro i' hi' j' hj'
  obtain_dep ⟨i,hi,rfl⟩ := (all w i').mp hi'
  obtain_dep ⟨j,hj,rfl⟩ := (all w j').mp hj'
  obtain_dep ⟨n,hn,first⟩ := tracks_bound Z hw fe index hi
  obtain_dep ⟨m,hm,second⟩ := tracks_bound Z hw fe index hj
  obtain_dep ⟨u,v,move,au,av⟩ := ((ext _ _).mp uv).2.2 (ι n) ((mem).mpr hn) (ι m) ((mem).mpr hm)
  obtain_dep ⟨a,b,ab,rfl,rfl⟩ := image_entry_pull_l kp Z'.1 ι inj all move
  obtain_dep ⟨x,hx,xa⟩ := read_track Z py index c a
  obtain_dep ⟨y,hy,yb⟩ := read_track Z py index c b
  exact ⟨ι x,ι y,(edge x y f).mp (act.2 a b ab c hc x hx y hy xa yb),
    track_approx Z Z' ι inj all hw index hc hi first xa tx au,
    track_approx Z Z' ι inj all hw index hc hj second yb ty av⟩

end InfinitaryCombinatorics.Formalizations.UniversalNull.Prefix
