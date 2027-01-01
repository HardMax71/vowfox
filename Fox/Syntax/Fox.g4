grammar Fox;

document
    : (library | unit | flow | migration) EOF
    ;

library : 'library' path declaration+ ;
unit
    : 'module' path versionLabel? include* declaration* policy* process
      annotation*
    ;
versionLabel : 'version' NAT ;
path : NAME ('.' NAME)* ;
include : 'import' path '{' selection (',' selection)* '}' ;
selection : NAME ('as' NAME)? ;
declaration
    : ('key' | 'instant') NAME
    | 'type' NAME '=' domain
    | ('source' | 'sink') NAME '=' variant ('|' variant)*
    ;
domain
    : 'Int' '[' NAT '..' NAT ']'
    | 'decimal' '[' DECIMAL '..' DECIMAL ']'
    | 'optional' '[' NAME ']'
    | 'sequence' '[' NAME ',' NAT ']'
    | 'set' '[' NAME ',' NAT ']'
    | NAME ('|' NAME)+
    ;
variant : NAME ('(' fields ')')? ;
fields : field (',' field)* ;
field : ID ':' NAME ;
policy : 'policy' ID '(' fields ')' '->' NAME '{' policyBody '}' ;
policyBody
    : ('when' expr '->' expr)+ ('else' '->' expr)?
    | 'match' expr '{' (tags '->' expr)+ '}'
    ;
tags : NAME ('|' NAME)* ;

process
    : 'process' NAME 'by' NAME '{'
        ('fixed' field)*
        'state' variant ('|' variant)*
        start+ block*
        'otherwise' 'reject' NAME
      '}'
    ;
start : 'start' input handler ;
block : 'in' pattern ('|' pattern)* '{' route+ '}' ;
route : 'on' input handler | 'after' duration '->' move ;
duration : TIME | DURATION ;
pattern : NAME bindings? ;
port : NAME '.' NAME ;
input : port bindings? ;
bindings : '(' binding (',' binding)* ')' ;
binding : ID ('as' ID)? ;
handler : body | '{' body '}' ;
body
    : ('matching' names 'else' '->' refusal)?
      ('require' expr 'else' '->' refusal)?
      ( '->' result
      | ('when' expr '->' result)+ ('else' '->' result)?
      | 'match' expr '{' (tags '->' result)+ '}'
      )
    ;
names : ID (',' ID)* ;
refusal : 'reject' NAME ;
result : refusal | move ;
move : record ('emit' request)* ;
record : NAME arguments? ;
request : port arguments? ;
arguments : '(' argument (',' argument)* ')' ;
argument : ID ('=' expr)? ;

expr : disjunction ('implies' expr)? ;
disjunction : conjunction ('or' conjunction)* ;
conjunction : negation ('and' negation)* ;
negation : 'not' negation | comparison ;
comparison
    : sum (('==' | '!=' | '<' | '<=' | '>' | '>=') sum)?
    | 'state' 'is' (NAME | 'fresh')
    | 'event' 'is' port
    ;
sum : product (('+' | '-') product)* ;
product : atom (('*' | '/') NAT)* ;
atom
    : '(' expr ')'
    | ('event' | 'state' | 'next') '.' ID
    | ('round_down' | 'round_up' | 'round_half_up') '(' expr ')'
    | ID ('(' expr (',' expr)* ')')?
    | NAME | NAT | DECIMAL | TIME | KEY | 'true' | 'false'
    | '[' (NAME (',' NAME)*)? ']'
    | '(' 'if' expr 'then' expr 'else' expr ')'
    ;

annotation
    : invariant | contract | completeness | cover | example | exchange | progress
    | commitment | journal | history | undo
    ;
invariant : 'invariant' NAME '{' 'in' tags 'always' expr '}' ;
contract
    : 'contract' NAME ('within' 'valid')? '{' premise 'must' outcome '}'
    | 'contract' NAME '{' 'per' 'case' 'at' 'most' NAT port '}'
    ;
completeness : 'contracts' 'complete' ('otherwise' refusal)? ;
cover : 'cover' NAME '{' premise ('yields' outcome)? '}' ;
premise
    : 'in' (('fresh' | 'any' | tags) 'on' ('any' | port)
           | tags 'after' duration) ('when' expr)?
    ;
outcome
    : 'reject' NAME
    | 'commit' (record | 'to' NAME ('ensuring' expr)?) 'requests' requestCheck
    | 'not' 'emit' port
    ;
requestCheck : 'any' | 'exactly' '[' (request (',' request)*)? ']' ;
example
    : 'example' NAME '{' ('given' names ':' NAME)* ('in' record)? step+ '}'
    ;
step
    : ('at' duration)? (request | 'undo') '->' (move 'then')? result
    | 'at' duration 'wake' '->' ('idle' | move)
    ;
exchange
    : 'exchange' NAME '{'
        'send' port 'by' names
        'pending' tags
        'receive' port ('|' port)*
        ('cancel' port)?
      '}'
    ;
progress
    : 'progress' NAME '{' 'from' tags 'eventually' tags
        ('assuming' assumption (',' assumption)*)? '}'
    ;
assumption : 'timers' | port ;

commitment
    : 'commitment' NAME '{'
        'issue' ('in' NAME)? 'on' port
        'keep' names
        'pending' tags
        ('partial' 'on' port 'remaining' ID 'from' ID)?
        'settle' 'on' port ('into' NAME | deadline)
        cancellation?
      '}'
    ;
cancellation
    : 'cancel' ('in' NAME)? 'on' port 'into' NAME
      ('compensate' NAME 'on' port 'into' NAME)?
    ;
deadline
    : 'deadline' ID ('inclusive' | 'exclusive') '{'
        'check' 'on' port 'at' ID 'overdue' NAME
        'receipt' 'at' ID 'timely' NAME 'late' NAME
      '}'
    ;
undo : 'undo' '{' ('reversible' 'in' tags 'on' port)+ '}' ;
journal
    : 'journal' NAME 'by' NAME '{'
        'amend' 'by' NAME 'correct' 'by' NAME 'reverse' 'by' NAME
      '}'
    ;
history : 'history' NAME '{' posting+ '}' ;
posting
    : KEY ( request
        | 'amend' 'by' NAME 'to' NAT
        | 'correct' KEY 'by' NAME 'to' NAT
        | 'reverse' KEY 'by' NAME )
      '->' result
    ;

flow
    : 'flow' NAME versionLabel? '{' participant+ connection* constraint* inlet* assertion* '}'
    ;
participant : 'use' path 'as' NAME ('finish' tags)? ;
endpoint : NAME '.' (port | endpoint) ;
place : NAME '.' (port | place) ;
connection : 'link' endpoint '->' endpoint ;
constraint
    : 'avoid' (port | place) ('and' (port | place))*
    | 'capacity' NAME NAT 'when' (port | place) ('|' (port | place))*
    ;
inlet
    : 'accept' endpoint | 'offer' NAME '.' (request | inner)
    | 'accept' NAME '.' ('undo' | 'amend' | 'correct' | 'reverse')
    | 'offer' NAME '.' ('amend' | 'correct') '(' NAT ')'
    ;
inner : NAME '.' (request | inner) ;
assertion : 'check' (NAT 'cases')? proposition ;
proposition : alternative ('implies' proposition)? ;
alternative : combination ('or' combination)* ;
combination : primary ('and' primary)* ;
primary
    : 'not' primary
    | '(' proposition ')'
    | ('always' | 'possible' | 'eventually' | 'AG' | 'EF' | 'AF' | 'EG' | 'AX' | 'EX')
        '(' proposition ')'
    | ('AU' | 'EU') '(' proposition ',' proposition ')'
    | (port | place | 'finished') ('[' NAT ']')?
    | 'deadlock'
    ;

migration
    : 'migrate' path 'process' NAME '{'
      ( 'state' pattern '->' record
      | ('source' | 'sink') input '->' request
      )+ '}'
    | 'migrate' path 'process' NAME '{' entitlement+ '}'
    | 'migrate' path 'process' NAME 'convert' '{' conversion+ '}'
    ;
conversion : 'state' pattern ('when' expr)? '->' record ;
entitlement
    : 'contract' NAME '{' 'sink' port '(' ID 'as' ID ')'
      (('per' NAT 'requests')? 'ensuring' expr | 'per' 'case' 'always' expr) '}'
    ;

DECIMAL : DIGITS '.' [0-9]+ ;
TIME : DIGITS 'ms' ;
DURATION : DIGITS ('s' | 'min' | 'h' | 'd') ;
NAT : DIGITS ;
fragment DIGITS : '0' | [1-9] [0-9]* ;
NAME : [A-Z] [a-zA-Z0-9]* ;
ID : [a-z] [a-zA-Z0-9_]* ;
KEY : '"' [A-Za-z0-9_@.-]+ '"' ;
WHITESPACE : [ \t\r\n]+ -> skip ;
COMMENT : '//' ~[\r\n]* -> skip ;
