import Init

namespace CausalSpectrum.ObservableLoop.PoemInvariant

def poem : List String :=
  [ "i saw writen in the stars,"
  , "im ill with random hands free orgasms now."
  , "im litle scary and little horny to go outside,"
  , "it can trigger anytime."
  , "hope it will be hillarious for involved and audience"
  , "//eerrop"
  ]

/-- The speaker's words, self-description and attitudes belong to the frame. -/
structure Frame where
  words : List String
  describesSelfAsIll : Bool
  afraidOfGoingOut : Bool
  wantsToGoOut : Bool
  hopesParticipantsLaugh : Bool
  hopesAudienceLaughs : Bool

def authoredFrame : Frame :=
  { words := poem
    describesSelfAsIll := true
    afraidOfGoingOut := true
    wantsToGoOut := true
    hopesParticipantsLaugh := true
    hopesAudienceLaughs := true }

inductive Location where
  | inside
  | outside

/-- The bodily event, the speaker's decision and others' reactions are
separate coordinates. An unobserved reaction has value none. -/
structure Round where
  spontaneousEvent : Bool
  destination : Location
  participantLaughed : Option Bool
  audienceLaughed : Option Bool

structure State where
  frame : Frame
  location : Location
  history : List Round

def initial : State :=
  { frame := authoredFrame, location := .inside, history := [] }

def Holds (s : State) : Prop :=
  s.frame = authoredFrame

theorem initial_holds : Holds initial := rfl

/-- The frame survives every round. A round appends an observation and records
the speaker's destination. -/
def step (s : State) (r : Round) : State :=
  { frame := s.frame
    location := r.destination
    history := s.history ++ [r] }

def run (s : State) : List Round → State
  | [] => s
  | r :: rs => run (step s r) rs

theorem step_preserves (s : State) (r : Round) (h : Holds s) :
    Holds (step s r) := h

theorem run_preserves (s : State) (rs : List Round) (h : Holds s) :
    Holds (run s rs) := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih => exact ih (step s r) (step_preserves s r h)

theorem structural_invariant (rs : List Round) :
    (run initial rs).frame = authoredFrame :=
  run_preserves initial rs initial_holds

theorem whole_poem_survives (rs : List Round) :
    (run initial rs).frame.words = poem :=
  congrArg Frame.words (structural_invariant rs)

/-- Each combination is available at every finite prefix. In particular,
a spontaneous event can occur on the very next round at any prefix.
Both destinations and all reaction values are available with or without it. -/
theorem every_prefix_admits
    (rs : List Round) (event : Bool) (destination : Location)
    (participant audience : Option Bool) :
    ∃ r : Round,
      r.spontaneousEvent = event ∧
      (step (run initial rs) r).location = destination ∧
      r.participantLaughed = participant ∧
      r.audienceLaughed = audience ∧
      Holds (step (run initial rs) r) := by
  exact ⟨⟨event, destination, participant, audience⟩,
    rfl, rfl, rfl, rfl,
    step_preserves _ _ (structural_invariant rs)⟩

#print axioms structural_invariant
#print axioms whole_poem_survives
#print axioms every_prefix_admits

end CausalSpectrum.ObservableLoop.PoemInvariant
